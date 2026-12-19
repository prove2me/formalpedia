-- Prove2me | Theorems.hex_9a.hex_2b.Thm_AutobidInapprox_poa_spread_reserves
-- name    : AutobidInapprox.poa_spread_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:41.012278+00:00
-- url     : https://prove2.me/theorems/9a2b342c-9565-5a54-a7fb-d4d04d922704
-- title:
--   With reserves and arbitrary signals: $\kappa\,\mathrm{OPT}\le(2\kappa-1)\mathrm{Wel}$ for fully allocating equilibria
-- statement:
--   This result extends the multiplier-spread price-of-anarchy bound to autobidding equilibria with arbitrary reserve prices and signals.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). Suppose its multipliers are within a factor $\kappa\ge1$ of each other ($m_i\le\kappa m_{i'}$ for all $i,i'$), and that every item is fully allocated. Then
--
--   $$
--   \kappa\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\kappa-1)\,\mathrm{Rev}(x)
--   \qquad\text{and}\qquad
--   \kappa\,\mathrm{OPT}\le(2\kappa-1)\,\mathrm{Wel}(x).
--   $$
--
--   Since multipliers lie in $[1,M]$, one may always take $\kappa=M$, which gives $\mathrm{OPT}/\mathrm{Wel}\le2-1/M$ for fully allocating equilibria with reserves and signals.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread price of anarchy with arbitrary reserve prices and signals** (Definition
2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an autobidding
equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with nonnegative
values, whose multipliers are within a factor `κ ≥ 1` of each other (`m_i ≤ κ m_{i'}`), and suppose
every item is fully allocated. Then `κ (OPT - Wel(x)) ≤ (κ - 1) Rev(x)` and
`κ · OPT ≤ (2κ - 1) · Wel(x)`. -/
theorem poa_spread_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤ (κ - 1) * I.revenue m x ∧
      κ * I.optAllocWelfare ≤ (2 * κ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
