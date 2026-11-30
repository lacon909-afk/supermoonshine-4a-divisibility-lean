import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Basic

open scoped BigOperators

namespace Supermoonshine4A

open Polynomial

abbrev P := Polynomial ℤ

private theorem power_difference_even (u v w : P) (huv : u - v = 2 * w) (k : ℕ) :
    ∃ r : P, u ^ k - v ^ k = 2 * r := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r * u + v ^ k * w, ?_⟩
      calc
        u ^ (k + 1) - v ^ (k + 1) = (u ^ k - v ^ k) * u + v ^ k * (u - v) := by
          rw [pow_succ, pow_succ]
          ring
        _ = 2 * (r * u + v ^ k * w) := by rw [hr, huv]; ring

private theorem divisor_from_product (n : ℕ) (z : ℤ) (h : (24 : ℤ) ∣ (n : ℤ) * z) :
    ((24 / Nat.gcd 24 n : ℕ) : ℤ) ∣ z := by
  let g := Nat.gcd 24 n
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n (by decide)
  have h24 : g * (24 / g) = 24 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 24 n)
  have hn : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right 24 n)
  have hdvd : 24 ∣ n * z.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  change 24 / g ∣ z.natAbs
  have hmul : g * (24 / g) ∣ g * ((n / g) * z.natAbs) := by
    rw [← mul_assoc, h24, hn]
    exact hdvd
  have hcop : Nat.Coprime (24 / g) (n / g) := Nat.coprime_div_gcd_div_gcd hgpos
  exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hgpos hmul)

/-- If the roots of two 24th powers agree modulo 2, the half-sum with coefficients
1 and 3 is integral and has the divisibility required by the Witten index. -/
theorem two_powers (u v : P) (huv : (2 : P) ∣ u - v) :
    ∃ h : P, 2 * h = u ^ 24 + 3 * v ^ 24 ∧
      ∀ n : ℕ, ((24 / Nat.gcd 24 n : ℕ) : ℤ) ∣ h.coeff n := by
  obtain ⟨w, hw⟩ := huv
  obtain ⟨r, hr⟩ := power_difference_even u v w hw 24
  obtain ⟨s, hs⟩ := power_difference_even u v w hw 23
  have hdifference : derivative u - derivative v = 2 * derivative w := by
    have hd := congrArg derivative hw
    simpa only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add] using hd
  have hd : derivative u = derivative v + 2 * derivative w := by linear_combination hdifference
  have h23 : u ^ 23 = v ^ 23 + 2 * s := by linear_combination hs
  let h : P := r + 2 * v ^ 24
  have hh : 2 * h = u ^ 24 + 3 * v ^ 24 := by
    dsimp [h]
    linear_combination -hr
  refine ⟨h, hh, fun n => ?_⟩
  let k := s * derivative u + v ^ 23 * derivative w + 2 * v ^ 23 * derivative v
  have hinner : u ^ 23 * derivative u + 3 * v ^ 23 * derivative v = 2 * k := by
    dsimp [k]
    rw [h23]
    linear_combination v ^ 23 * hd
  have hD : 2 * derivative h = 48 * k := by
    have hder := congrArg derivative hh
    simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_pow, C_eq_natCast,
      zero_mul, zero_add] at hder
    calc
      2 * derivative h = 24 * (u ^ 23 * derivative u + 3 * v ^ 23 * derivative v) := by
        linear_combination hder
      _ = 48 * k := by rw [hinner]; ring
  apply divisor_from_product
  cases n with
  | zero => simp
  | succ n =>
      have hc := congrArg (fun p : P => p.coeff n) hD
      simp only [coeff_ofNat_mul, coeff_derivative] at hc
      refine ⟨k.coeff n, ?_⟩
      rw [Nat.cast_succ]
      rw [mul_comm (h.coeff (n + 1))] at hc
      omega

/-- Finite approximation to the 24th root of `q T₄A`. -/
noncomputable def oddProduct : ℕ → P
  | 0 => 1
  | N + 1 => oddProduct N * (1 + X ^ (2 * N + 1))

/-- The factors have the same first `N` coefficients as `(1+q^(2j))/(1-q^(2j))`. -/
noncomputable def evenRatio (N : ℕ) : ℕ → P
  | 0 => 1
  | j + 1 => evenRatio N j * (1 + 2 * ∑ k ∈ Finset.range N, X ^ (2 * (j + 1) * (k + 1)))

private theorem evenRatio_congr (N j : ℕ) : (2 : P) ∣ evenRatio N j - 1 := by
  induction j with
  | zero => exact ⟨0, by simp [evenRatio]⟩
  | succ j ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r + evenRatio N j * ∑ k ∈ Finset.range N, X ^ (2 * (j + 1) * (k + 1)), ?_⟩
      rw [evenRatio]
      linear_combination hr

/-- Coefficients through degree `N` agree with those of the formal products
`q / Δ` and `q T₄A` respectively. -/
noncomputable def inverseDeltaPolynomial (N : ℕ) : P :=
  (oddProduct N * evenRatio N N) ^ 24

noncomputable def class4APolynomial (N : ℕ) : P := (oddProduct N) ^ 24

theorem finite_products (N : ℕ) :
    ∃ h : P, 2 * h = inverseDeltaPolynomial N + 3 * class4APolynomial N ∧
      ∀ n : ℕ, ((24 / Nat.gcd 24 n : ℕ) : ℤ) ∣ h.coeff n := by
  refine two_powers (oddProduct N * evenRatio N N) (oddProduct N) ?_
  obtain ⟨r, hr⟩ := evenRatio_congr N N
  refine ⟨oddProduct N * r, ?_⟩
  linear_combination oddProduct N * hr

/-- The integer coefficient model of Eq. (68). The separate equality certifies
that dividing the numerator by 2 introduces no fractional part. -/
theorem equation68 (n : ℕ) :
    ∃ coefficient : ℤ,
      2 * coefficient = (inverseDeltaPolynomial n).coeff n + 3 * (class4APolynomial n).coeff n ∧
      ((24 / Nat.gcd 24 n : ℕ) : ℤ) ∣ coefficient := by
  obtain ⟨h, hh, hdiv⟩ := finite_products n
  refine ⟨h.coeff n, ?_, hdiv n⟩
  simpa only [coeff_add, coeff_ofNat_mul] using congrArg (fun p : P => p.coeff n) hh

end Supermoonshine4A

#print axioms Supermoonshine4A.equation68

namespace Supermoonshine4A

open Polynomial

private theorem coeff_one_twentyFourth (u : P) (h₀ : u.coeff 0 = 1) (h₁ : u.coeff 1 = 1) :
    (u ^ 24).coeff 1 = 24 := by
  have h := congrArg (fun p : P => (constantCoeff : P →+* ℤ) p)
    (derivative_pow u 24)
  have hh : (constantCoeff : P →+* ℤ) u = 1 := h₀
  simp only [map_mul, map_pow, hh, one_pow, mul_one, coeff_C_zero] at h
  have hd : ∀ v : P, (constantCoeff : P →+* ℤ) (derivative v) = v.coeff 1 := by
    intro v
    change (derivative v).coeff 0 = v.coeff 1
    simp [coeff_derivative]
  rw [hd, hd, h₁, mul_one] at h
  change (u ^ 24).coeff 1 = (C (24 : ℤ)).coeff 0 at h
  simpa using h

private theorem odd_root_one : oddProduct 1 = (1 + X : P) := by
  simp [oddProduct]

private theorem inverse_root_one : oddProduct 1 * evenRatio 1 1 = (1 + X : P) * (1 + 2 * X ^ 2) := by
  simp [odd_root_one, evenRatio]

theorem class4A_first_coefficient : (class4APolynomial 1).coeff 1 = 24 := by
  unfold class4APolynomial
  rw [odd_root_one]
  apply coeff_one_twentyFourth <;> simp [coeff_add, coeff_one]

theorem inverseDelta_first_coefficient : (inverseDeltaPolynomial 1).coeff 1 = 24 := by
  unfold inverseDeltaPolynomial
  rw [inverse_root_one]
  have h : (1 + X : P) * (1 + 2 * X ^ 2) = 1 + X + 2 * X ^ 2 + 2 * X ^ 3 := by ring
  rw [h]
  apply coeff_one_twentyFourth <;> norm_num [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_one]

/-- The eta quotient in the paper has constant Laurent coefficient 24. Using
the convention with zero constant term for `T₄A` changes the index-one test. -/
theorem normalized_series_fails_at_one :
    let a := (inverseDeltaPolynomial 1).coeff 1
    let c := (class4APolynomial 1).coeff 1 - 24
    ¬ (24 : ℤ) ∣ (a + 3 * c) / 2 := by
  simp only [inverseDelta_first_coefficient, class4A_first_coefficient]
  decide

theorem equation68_normalized_from_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ coefficient : ℤ,
      2 * coefficient = (inverseDeltaPolynomial n).coeff n +
          3 * (class4APolynomial n - 24 * X).coeff n ∧
      ((24 / Nat.gcd 24 n : ℕ) : ℤ) ∣ coefficient := by
  have hnot : 1 ≠ n := by omega
  have hsame : (class4APolynomial n - 24 * X).coeff n = (class4APolynomial n).coeff n := by
    simp [coeff_sub, coeff_ofNat_mul, coeff_X, hnot]
  simpa only [hsame] using equation68 n

end Supermoonshine4A

#print axioms Supermoonshine4A.normalized_series_fails_at_one
#print axioms Supermoonshine4A.equation68_normalized_from_two

namespace Supermoonshine4A

open Polynomial

private def SameCoeffs (n : ℕ) (p q : P) : Prop :=
  ∀ i ≤ n, p.coeff i = q.coeff i

private theorem SameCoeffs.mul {n : ℕ} {p q r s : P}
    (hp : SameCoeffs n p q) (hr : SameCoeffs n r s) : SameCoeffs n (p * r) (q * s) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have hab' := Finset.mem_antidiagonal.mp hab
  rw [hp _ (by omega), hr _ (by omega)]

private theorem SameCoeffs.pow {n : ℕ} {p q : P} (hp : SameCoeffs n p q) (k : ℕ) :
    SameCoeffs n (p ^ k) (q ^ k) := by
  induction k with
  | zero => simp [SameCoeffs]
  | succ k ih => simpa [pow_succ] using ih.mul hp

private theorem oddProduct_stable (n : ℕ) : ∀ N, n ≤ N → SameCoeffs n (oddProduct N) (oddProduct n) := by
  apply Nat.le_induction
  · intro i hi
    rfl
  · intro N hn ih
    have hfactor : SameCoeffs n (1 + X ^ (2 * N + 1)) 1 := by
      intro i hi
      have hne : 2 * N + 1 ≠ i := by omega
      simp [coeff_X_pow, hne, Ne.symm hne]
    simpa only [oddProduct, mul_one] using ih.mul hfactor

private noncomputable def evenFactor (N j : ℕ) : P :=
  1 + 2 * ∑ k ∈ Finset.range N, X ^ (2 * (j + 1) * (k + 1))

private theorem evenFactor_stable (n j : ℕ) : ∀ N, n ≤ N →
    SameCoeffs n (evenFactor N j) (evenFactor n j) := by
  apply Nat.le_induction
  · intro i hi
    rfl
  · intro N hn ih i hi
    have hexp : i < 2 * (j + 1) * (N + 1) := by
      have hle : N + 1 ≤ 2 * (j + 1) * (N + 1) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    simpa [evenFactor, Finset.sum_range_succ, coeff_add, coeff_ofNat_mul, coeff_X_pow,
      ne_of_gt hexp, ne_of_lt hexp] using ih i hi

private theorem evenFactor_late {n N j : ℕ} (hj : n ≤ j) :
    SameCoeffs n (evenFactor N j) 1 := by
  intro i hi
  have hterm (k : ℕ) : (X ^ (2 * (j + 1) * (k + 1)) : P).coeff i = 0 := by
    have hle : j + 1 ≤ 2 * (j + 1) * (k + 1) := by
      have h := Nat.le_mul_of_pos_right (2 * (j + 1)) (Nat.succ_pos k)
      rw [Nat.succ_eq_add_one] at h
      omega
    have hne : 2 * (j + 1) * (k + 1) ≠ i := by omega
    simp [coeff_X_pow, hne, Ne.symm hne]
  simp [evenFactor, coeff_sum, hterm]

private theorem evenRatio_inner_stable {n N : ℕ} (hn : n ≤ N) (j : ℕ) :
    SameCoeffs n (evenRatio N j) (evenRatio n j) := by
  induction j with
  | zero => intro i hi; rfl
  | succ j ih =>
      simpa only [evenRatio, evenFactor] using ih.mul (evenFactor_stable n j N hn)

private theorem evenRatio_outer_stable (n N : ℕ) : ∀ j, n ≤ j →
    SameCoeffs n (evenRatio N j) (evenRatio N n) := by
  apply Nat.le_induction
  · intro i hi
    rfl
  · intro j hj ih
    simpa only [evenRatio, evenFactor, mul_one] using ih.mul (evenFactor_late (N := N) hj)

/-- Both coefficients are unchanged if the product cutoff increases beyond their degree. -/
theorem finite_products_stable (n N : ℕ) (hn : n ≤ N) :
    (inverseDeltaPolynomial N).coeff n = (inverseDeltaPolynomial n).coeff n ∧
    (class4APolynomial N).coeff n = (class4APolynomial n).coeff n := by
  have he : SameCoeffs n (evenRatio N N) (evenRatio n n) :=
    fun i hi => (evenRatio_outer_stable n N N hn i hi).trans (evenRatio_inner_stable hn n i hi)
  have hb : SameCoeffs n (oddProduct N) (oddProduct n) := oddProduct_stable n N hn
  exact ⟨((hb.mul he).pow 24) n le_rfl, (hb.pow 24) n le_rfl⟩

/-- Formal series obtained by stabilizing the inverse-discriminant polynomials. -/
noncomputable def inverseDeltaSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (inverseDeltaPolynomial n).coeff n

/-- Formal series obtained by stabilizing the `4A` eta-quotient polynomials. -/
noncomputable def class4ASeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (class4APolynomial n).coeff n

theorem formal_series_coefficients (n N : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff ℤ n inverseDeltaSeries = (inverseDeltaPolynomial N).coeff n ∧
    PowerSeries.coeff ℤ n class4ASeries = (class4APolynomial N).coeff n := by
  obtain ⟨ha, hb⟩ := finite_products_stable n N hn
  simp [inverseDeltaSeries, class4ASeries, ha, hb]

/-- Equation (68) as a statement about a single formal power series. -/
theorem equation68_formal : ∃ h : PowerSeries ℤ,
    2 * h = inverseDeltaSeries + 3 * class4ASeries ∧
    ∀ n : ℕ, ((24 / Nat.gcd 24 n : ℕ) : ℤ) ∣ PowerSeries.coeff ℤ n h := by
  classical
  let h := PowerSeries.mk fun n => Classical.choose (equation68 n)
  refine ⟨h, ?_, ?_⟩
  · ext n
    have he := (Classical.choose_spec (equation68 n)).1
    have h2 : (2 : PowerSeries ℤ) = PowerSeries.C ℤ 2 := by simp
    have h3 : (3 : PowerSeries ℤ) = PowerSeries.C ℤ 3 := by simp
    rw [h2, h3, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul]
    simpa only [inverseDeltaSeries, class4ASeries, h, PowerSeries.coeff_mk] using he
  · intro n
    simpa [h] using (Classical.choose_spec (equation68 n)).2

end Supermoonshine4A

#print axioms Supermoonshine4A.equation68_formal
#print axioms Supermoonshine4A.formal_series_coefficients
