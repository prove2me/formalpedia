-- Prove2me | Theorems.hex_c0.hex_06.Thm_AutobidInapprox_sbe_large_cap_approx
-- name    : AutobidInapprox.sbe_large_cap_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:31:13.058481+00:00
-- url     : https://prove2.me/theorems/c00602c0-c82e-546c-a1dc-5d08027bcc24
-- title:
--   Price-of-anarchy instance with $(1-\beta)M\varepsilon>1$: every $\beta$-approximate equilibrium has welfare $1+\varepsilon$
-- statement:
--   Fix $0<\varepsilon\le1$, a multiplier cap $M$, and a slack $0\le\beta<1$ with
--
--   $$
--   (1-\beta)\,M\varepsilon>1\qquad\text{and}\qquad 1+\beta\le(1+\varepsilon)(1-\beta)^2 .
--   $$
--
--   Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, and no reserve prices; the optimal welfare is $2$. Every $\beta$-approximate autobidding equilibrium $(m,x)$ (Definition 2.5) has welfare
--
--   $$
--   \mathrm{Wel}(x)=1+\varepsilon .
--   $$
--
--   This extends the large-cap half of the cap dichotomy for the Proposition 2.6 example to approximate equilibria, for every cap above the threshold $1/((1-\beta)\varepsilon)$, not only the cap $M=2/\varepsilon$. Above that threshold autobidder $1$ cannot afford, even approximately, autobidder $0$'s bid on item $1$ when autobidder $0$ is at the cap. Autobidder $0$, if paced below the cap, must win item $1$ to account for its free value from item $0$. Together with the small-cap result for $M\varepsilon<1-\beta$, the welfare of approximate equilibria of this instance is determined outside the window $1-\beta\le M\varepsilon\le1/(1-\beta)$ around the exact threshold $M\varepsilon=1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Large caps keep approximate equilibria of the price-of-anarchy instance inefficient**
(Definition 2.5 and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1`, a cap `M` and a
slack `0 ≤ β < 1` with `(1 − β) M ε > 1` and `1 + β ≤ (1 + ε)(1 − β)²`, consider two autobidders and
two items with values `(1, ε)` and `(0, 1)` and no reserve prices. Every `β`-approximate
autobidding equilibrium has welfare `1 + ε`, while the optimal welfare is `2`. -/
theorem sbe_large_cap_approx (ε M β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hMε : 1 < (1 - β) * (M * ε)) (hβε : 1 + β ≤ (1 + ε) * (1 - β) ^ 2) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    ∀ m x, I.IsApproxEquilibrium β m x → I.welfare x = 1 + ε := by
  sorry

end AutobidInapprox
