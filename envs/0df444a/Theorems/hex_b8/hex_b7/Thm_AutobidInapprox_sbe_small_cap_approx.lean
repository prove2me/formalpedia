-- Prove2me | Theorems.hex_b8.hex_b7.Thm_AutobidInapprox_sbe_small_cap_approx
-- name    : AutobidInapprox.sbe_small_cap_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:29:53.691885+00:00
-- url     : https://prove2.me/theorems/b8b78baa-bbbd-5df9-8740-9f70d052b927
-- title:
--   Price-of-anarchy instance with $M\varepsilon<1-\beta$: every $\beta$-approximate equilibrium is optimal
-- statement:
--   Fix $0<\varepsilon\le1$, a multiplier cap $M$, and a slack $0\le\beta<1$ with
--
--   $$
--   M\varepsilon<1-\beta .
--   $$
--
--   Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, and no reserve prices. Every $\beta$-approximate autobidding equilibrium $(m,x)$ (Definition 2.5) has the optimal welfare
--
--   $$
--   \mathrm{Wel}(x)=2 .
--   $$
--
--   Under the relaxed top-bid condition of Definition 2.5, a winner's bid only has to be within a factor $1-\beta$ of the highest bid. Autobidder $0$'s bid on item $1$ is at most $M\varepsilon$, which stays below the factor $1-\beta$ of autobidder $1$'s bid $m_1\ge1$, so autobidder $0$ cannot win any part of item $1$. Autobidder $1$ bids $0$ on item $0$ and cannot win any of it either. This extends the small-cap half of the cap dichotomy for the Proposition 2.6 example to approximate equilibria, with the threshold shifted from $1$ to $1-\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Small caps make approximate equilibria of the price-of-anarchy instance optimal**
(Definition 2.5 and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1`, a cap `M`
and a slack `0 ≤ β < 1` with `M ε < 1 − β`, consider two autobidders and two items with values
`(1, ε)` and `(0, 1)` and no reserve prices. Every `β`-approximate autobidding equilibrium has
the optimal welfare `2`. -/
theorem sbe_small_cap_approx (ε M β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hMε : M * ε < 1 - β) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    ∀ m x, I.IsApproxEquilibrium β m x → I.welfare x = 2 := by
  sorry

end AutobidInapprox
