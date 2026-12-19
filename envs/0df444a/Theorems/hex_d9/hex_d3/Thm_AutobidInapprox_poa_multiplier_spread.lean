-- Prove2me | Theorems.hex_d9.hex_d3.Thm_AutobidInapprox_poa_multiplier_spread
-- name    : AutobidInapprox.poa_multiplier_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:16:01.524275+00:00
-- url     : https://prove2.me/theorems/d9d35377-e2a0-5c75-b0e8-9d97a600239d
-- title:
--   PoA at most $2-1/\kappa$ when equilibrium multipliers have spread $\kappa$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and no reserve prices. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1). Suppose its multipliers have spread at most $\kappa$, that is,
--
--   $$
--   m_i\le\kappa\,m_{i'}\qquad\text{for all autobidders }i,i' .
--   $$
--
--   Then
--
--   $$
--   \kappa\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2\kappa-1)\cdot\mathrm{Wel}(x).
--   $$
--
--   So the welfare loss of an equilibrium is governed by how far apart the multipliers are, not by the cap itself. Since multipliers lie in $[1,M]$, the spread is always at most $M$, and the theorem implies the cap bound $\mathrm{OPT}\le(2-1/M)\mathrm{Wel}$. At the other extreme, if all autobidders use the same multiplier ($\kappa=1$), the equilibrium is welfare-optimal. In the gadgets of the reductions, the inefficient equilibria are precisely those in which some autobidders bid at the cap $M$ while others bid near $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The price of anarchy is controlled by the spread of the equilibrium multipliers** (refinement of
Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). On an instance with nonnegative
values, no reserve prices and at least one autobidder, let `(m, x)` be an autobidding equilibrium
whose multipliers satisfy `m_i ≤ κ · m_{i'}` for all autobidders `i, i'`. Then
`κ · sup_{x*} Wel(x*) ≤ (2κ − 1) · Wel(x)`. In particular, an equilibrium with all multipliers equal
(`κ = 1`) is welfare-optimal. -/
theorem poa_multiplier_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.optAllocWelfare ≤ (2 * κ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
