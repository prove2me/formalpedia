-- Prove2me | Theorems.hex_6b.hex_e8.Thm_CyclicForrelation_Even_Supplement_weighted_biased_chebyshev
-- name    : CyclicForrelation.Even.Supplement.weighted_biased_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:56.533143+00:00
-- url     : https://prove2.me/theorems/6be85fd2-3812-53d1-88c9-33c5162dd60e
-- title:
--   Chebyshev for weighted biased sign means
-- statement:
--   Let $N=2^n$, $0\le\beta\le1$, $\varepsilon>0$, $\sigma\in\{\pm1\}$ and weights $w_y\in[-1,1]$ for $y\in\mathbb F_2^n$. Let $B(y)$ be independent signs with $\Pr[B(y)=b]=\frac{1+\beta\sigma b}{2}$ and $T=\frac1N\sum_y w_yB(y)$. Then
--   $$\Pr\Big[\Big|T-\beta\sigma\frac1N\sum_y w_y\Big|\ge2\varepsilon\Big]\le\frac{1}{4N\varepsilon^2}.$$
--
--   Indeed $\operatorname{Var}(T)=\frac{1-\beta^2}{N^2}\sum_y w_y^2\le\frac1N$. In Theorem 8 this is applied with $\beta=8\varepsilon$.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 16, the concentration step in the proof of Theorem 8 (Var bound after Eq. (24)).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- The Chebyshev step in the proof of Theorem 8: if the N signs B(y) are independent with
Pr[B(y) = b] = (1 + βσb)/2 and |w_y| ≤ 1, then the weighted mean N⁻¹ Σ_y w_y B(y) deviates from
its expectation βσ N⁻¹ Σ_y w_y by at least 2ε with probability at most 1/(4Nε²). -/
theorem weighted_biased_chebyshev (n : ℕ) (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    (σ : Bool) (w : Cube n → ℝ) (hw : ∀ y, |w y| ≤ 1) :
    ∑ B : Cube n → Bool, (∏ y, (1 + β * signValue σ * signValue (B y)) / 2) *
      (if 2 * ε ≤ |(∑ y, w y * signValue (B y)) / (cubeSize n : ℝ) -
          β * signValue σ * ((∑ y, w y) / (cubeSize n : ℝ))| then 1 else 0) ≤
      1 / (4 * (cubeSize n : ℝ) * ε ^ 2) := by sorry

end CyclicForrelation.Even.Supplement
