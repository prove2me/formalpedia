-- Prove2me | Theorems.hex_8e.hex_0b.Thm_CyclicForrelation_Even_biased_mean_chebyshev
-- name    : CyclicForrelation.Even.biased_mean_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:54.797163+00:00
-- url     : https://prove2.me/theorems/8e0b70ae-b145-5e0c-a81c-6ce4503bd25d
-- title:
--   Chebyshev bound $\Pr[\sigma T<2\varepsilon]\le 1/(4N\varepsilon^2)$
-- statement:
--   Let $N=2^n$, $0<\varepsilon$, $4\varepsilon\le1$ and $\sigma\in\{\pm1\}$. Let $B(y)$, $y\in\mathbb F_2^n$, be independent signs with $\Pr[B(y)=b]=\frac{1+4\varepsilon\sigma b}{2}$ (Eq. (15)), and let $T=\frac1N\sum_y B(y)$. Then
--   $$\Pr\big[\sigma T<2\varepsilon\big]\le\frac1{4N\varepsilon^2}.$$
--
--   Indeed $\mathbb E[\sigma T]=4\varepsilon$ and $\operatorname{Var}(T)=(1-16\varepsilon^2)/N$. In the proof of Theorem 4 this shows that the biased trace $T_{2m}$ has the sign of $\sigma$ and magnitude at least $2\varepsilon$ with probability at least $11/12$ when $N\varepsilon^2\ge3$.
--
--   **Formalization Note** The probability is written as the weighted sum over all $B$ of the product weights times the indicator.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 12, the Chebyshev step after Eq. (16) (with the law (15)).

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

namespace CyclicForrelation.Even

/-- The Chebyshev step after Eq. (16): if the N signs B(y) are independent with
Pr[B(y) = b] = (1 + 4εσb)/2, then Pr[σ · N⁻¹ Σ_y B(y) < 2ε] ≤ 1/(4Nε²). -/
theorem biased_mean_chebyshev (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε4 : 4 * ε ≤ 1) (σ : Bool) :
    ∑ B : Cube n → Bool, (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
      (if signValue σ * ((∑ y, signValue (B y)) / (cubeSize n : ℝ)) < 2 * ε then 1 else 0) ≤
      1 / (4 * (cubeSize n : ℝ) * ε ^ 2) := by sorry

end CyclicForrelation.Even
