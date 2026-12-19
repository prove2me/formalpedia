-- Prove2me | Theorems.hex_58.hex_d4.Thm_AutobidInapprox_sbe_large_cap_revenue
-- name    : AutobidInapprox.sbe_large_cap_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:28:34.977075+00:00
-- url     : https://prove2.me/theorems/58d4dde3-ea62-561b-b5f2-9fd606ee54fd
-- title:
--   Price-of-anarchy instance with $M\varepsilon>1$: equilibrium revenues fill $[1,\min(1+\varepsilon,M\varepsilon)]$
-- statement:
--   Fix $0<\varepsilon\le1$ and a multiplier cap $M\ge1$ with $M\varepsilon>1$. Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, and no reserve prices. The set of revenues of autobidding equilibria (Definition 2.1) is exactly
--
--   $$
--   \{\mathrm{Rev}(m,x):(m,x)\text{ is an autobidding equilibrium}\}=\bigl[\,1,\ \min(1+\varepsilon,\,M\varepsilon)\,\bigr].
--   $$
--
--   In this large-cap regime every equilibrium gives both items to autobidder $0$, whose payment is autobidder $1$'s bid $m_1$ on item $1$. That bid is constrained in three ways:
--
--   1. $m_1\ge1$ by the multiplier range;
--   2. $m_1\le1+\varepsilon$ by autobidder $0$'s RoS constraint;
--   3. $m_1\le M\varepsilon$, because autobidder $0$'s bid $m_0\varepsilon\le M\varepsilon$ must be the highest on item $1$.
--
--   Every value in the interval is attained by the multipliers $(M,r)$. For the cap $M=2/\varepsilon$ of Proposition 2.6 the interval is $[1,1+\varepsilon]$. For caps just above $1/\varepsilon$ the third constraint is the binding one.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Equilibrium revenues of the price-of-anarchy instance under a large cap** (Definition 2.1
and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` and a cap `M ≥ 1` with
`M ε > 1`, consider two autobidders and two items with values `(1, ε)` and `(0, 1)` and no reserve
prices. The set of revenues of autobidding equilibria is exactly `[1, min (1 + ε) (M ε)]`. -/
theorem sbe_large_cap_revenue (ε M : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hMε : 1 < M * ε) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    {r : ℝ | ∃ m x, I.IsEquilibrium m x ∧ r = I.revenue m x} = Set.Icc 1 (min (1 + ε) (M * ε)) := by
  sorry

end AutobidInapprox
