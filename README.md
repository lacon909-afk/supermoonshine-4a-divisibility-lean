# 魔群 4A 级数与超月光的整除性

Albert、Kaidi 与 Lin 在 2022 年预印本及 2023 年期刊版提出一个来自超月光 Witten 指数的问题。令 `F = q/Δ`，令 `G` 为 `q` 乘原文式 (77) 的 eta 商。对每个自然数 `n`，本文证明 `(F+3G)/2` 的第 `n` 个整数系数被 `24/gcd(24,n)` 整除。证明利用两个 24 次根模 2 相同，再对半和取形式导数。[期刊式 (68)、(77)](https://academic.oup.com/ptep/article/2023/3/033B06/7069349) · [预印本式 (3.35)、(3.44)](https://arxiv.org/abs/2210.14923)

原式的 eta 商比常数项为零的标准 McKay–Thompson 级数多 `24`。采用标准归一化时，整除性仍适用于 `n ≥ 2`，而 `n = 1` 的半和从 `48` 变成 `12`，因此该阶不满足整除。[Shimakura，注 3.9](https://arxiv.org/pdf/math/0104160)

- [中文论文](Supermoonshine4A.pdf) · [XeLaTeX 源码](Supermoonshine4A.tex)
- [Lean 源码](Supermoonshine4A.lean) 主定理 `Supermoonshine4A.equation68_formal` 验证整个整数形式幂级数的整除性。源码验证有限乘积截断稳定性、标准归一化在第一阶的反例与第二阶起的结论。论文给出系数模型与 eta 商的对应。

Yoshida 2026 已使用同一 eta 商的模 2 性质研究标准级数的幂。在所查公开共引文献和 GitHub 记录中，未找到式 (68) 半和整除性的全阶证明。[Yoshida 2026，附录 A](https://arxiv.org/html/2609.17359v1#A1) · [Lin 2023](https://arxiv.org/abs/2207.14076) · [Albert 等 2026](https://arxiv.org/abs/2610.36024)

使用 Lean 4.21.0 和 Mathlib v4.21.0 复验。

```sh
lake env lean --trust=0 -DwarningAsError=true Supermoonshine4A.lean
```
