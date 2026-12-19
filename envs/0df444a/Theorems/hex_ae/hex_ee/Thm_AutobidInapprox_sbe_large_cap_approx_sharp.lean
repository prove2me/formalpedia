-- Prove2me | Theorems.hex_ae.hex_ee.Thm_AutobidInapprox_sbe_large_cap_approx_sharp
-- name    : AutobidInapprox.sbe_large_cap_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:32:41.69607+00:00
-- url     : https://prove2.me/theorems/aeee372f-c324-59d2-84e6-cf2fe92b1de2
-- title:
--   Price-of-anarchy instance with $(1-\beta)M\varepsilon\le1$: an optimal $\beta$-approximate equilibrium exists
-- statement:
--   Fix $0<\varepsilon\le1$, a multiplier cap $M\ge1$, and a slack $0\le\beta<1$ with
--
--   $$
--   (1-\beta)\,M\varepsilon\le1 .
--   $$
--
--   Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, and no reserve prices. Then the multipliers $m=(M,M)$ with the allocation
--
--   $$
--   x=\begin{pmatrix}1&0\\0&1\end{pmatrix},
--   $$
--
--   which gives each item to the autobidder that values it most, form a $\beta$-approximate autobidding equilibrium (Definition 2.5) with the optimal welfare $\mathrm{Wel}(x)=2$.
--
--   This shows that the cap threshold in the large-cap result for approximate equilibria is sharp. When $(1-\beta)M\varepsilon>1$ (and $1+\beta\le(1+\varepsilon)(1-\beta)^2$), every $\beta$-approximate equilibrium has welfare $1+\varepsilon$. As soon as $(1-\beta)M\varepsilon\le1$, an optimal $\beta$-approximate equilibrium exists. The only constraint that binds is autobidder $1$'s approximate RoS constraint $(1-\beta)M\varepsilon\le1$ for the price it pays on item $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Sharpness of the large-cap threshold for approximate equilibria** (Definition 2.5 and
Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1`, a cap `M ≥ 1` and a slack
`0 ≤ β < 1` with `(1 − β) M ε ≤ 1`, consider two autobidders and two items with values `(1, ε)` and
`(0, 1)` and no reserve prices. Then both autobidders at the cap, `m = (M, M)`, with each item
given to the autobidder valuing it most, form a `β`-approximate autobidding equilibrium of
optimal welfare `2`. -/
theorem sbe_large_cap_approx_sharp (ε M β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hMε : (1 - β) * (M * ε) ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsApproxEquilibrium β ![M, M] ![![1, 0], ![0, 1]] ∧ I.welfare ![![1, 0], ![0, 1]] = 2 := by
  sorry

end AutobidInapprox
