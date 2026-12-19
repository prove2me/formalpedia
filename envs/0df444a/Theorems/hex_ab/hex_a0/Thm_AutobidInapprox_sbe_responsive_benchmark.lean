-- Prove2me | Theorems.hex_ab.hex_a0.Thm_AutobidInapprox_sbe_responsive_benchmark
-- name    : AutobidInapprox.sbe_responsive_benchmark
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:07:45.642739+00:00
-- url     : https://prove2.me/theorems/aba03d29-cdfc-5cea-af55-33473568d08a
-- title:
--   On the price-of-anarchy instance the responsive welfare benchmark equals OPT = 2, while all equilibria have welfare $1+\varepsilon$
-- statement:
--   Fix $0<\varepsilon<1$ and consider the instance with two autobidders and two items, values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. For all $0<\mu<1$, $\alpha,\beta\ge0$ and $T\ge1$,
--
--   $$
--   \sup\Bigl\{\tfrac1T\textstyle\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\ :\ (m^{(t)},x^{(t)})_{t\le T}\ \text{is an }(\alpha,\beta,\mu)\text{-approximate responsive learning sequence}\Bigr\}=2=\mathrm{OPT},
--   $$
--
--   whereas every autobidding equilibrium $(m,x)$ of the instance has $\mathrm{Wel}(x)=1+\varepsilon$.
--
--   So on this instance the welfare benchmark of Theorem 4.9 (Definition 4.7, with the constant $c>0$ chosen per sequence) coincides with the optimal welfare, although the best autobidding equilibrium achieves only $1+\varepsilon$, about half of it. The supremum is approached but not attained: the sequences used have welfare $2-\theta(1-\varepsilon)$ for $\theta\downarrow0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 and Theorem 4.9 (pp. 21-22), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The responsive welfare benchmark equals `OPT` on the price-of-anarchy instance**
(Definition 4.7 and Theorem 4.9, arXiv:2602.09110v1, pp. 21-22). For `0 < ε < 1` consider two
autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε` and no reserve prices.
For every `0 < μ < 1`, `α, β ≥ 0` and `T ≥ 1`, the supremum of the average welfare over all
`(α, β, μ)`-approximate responsive learning sequences of length `T` equals the optimal welfare `2`,
whereas every autobidding equilibrium of this instance has welfare `1 + ε`. -/
theorem sbe_responsive_benchmark (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    sSup {w | ∃ m x, I.IsResponsive T α β μ m x ∧ w = I.seqWelfare T x} = 2 ∧
      I.optAllocWelfare = 2 ∧ ∀ m x, I.IsEquilibrium m x → I.welfare x = 1 + ε := by
  sorry

end AutobidInapprox
