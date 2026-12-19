-- Prove2me | Theorems.hex_5f.hex_88.Thm_AutobidInapprox_capped_surplus_spread_reserves
-- name    : AutobidInapprox.capped_surplus_spread_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:09:00.217659+00:00
-- url     : https://prove2.me/theorems/5f8890a0-7829-5bee-b252-3758f43b0470
-- title:
--   Multiplier-spread capped-surplus bounds with reserves and signals (full allocation)
-- statement:
--   This result gives the multiplier-spread forms of the capped-surplus bounds for autobidding equilibria with arbitrary reserve prices and signals.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). Suppose every item is fully allocated and its multipliers are within a factor $\kappa\ge1$ of each other ($m_i\le\kappa m_{i'}$). Let
--
--   $$
--   \mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})
--   $$
--
--   be the surplus of the autobidders at the cap. Then
--
--   $$
--   \kappa\,\mathrm{OPT}+(\kappa-1)\,\mathrm{cs}\le(2\kappa-1)\,\mathrm{Wel}(x)
--   \qquad\text{and}\qquad
--   \kappa\,\mathrm{OPT}\le(2\kappa-1)\,\mathrm{Rev}(x)+\kappa\,\mathrm{cs}.
--   $$
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread capped-surplus bounds with arbitrary reserve prices and signals** (Definition 2.1,
p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an autobidding
equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with nonnegative
values whose multipliers are within a factor `κ ≥ 1` of each other (`m_i ≤ κ m_{i'}`), and suppose every item is fully allocated. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij})`,
`κ · OPT + (κ - 1) cs ≤ (2κ - 1) Wel(x)` and `κ · OPT ≤ (2κ - 1) Rev(x) + κ cs`. -/
theorem capped_surplus_spread_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.optAllocWelfare + (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * κ - 1) * I.welfare x ∧
    κ * I.optAllocWelfare ≤ (2 * κ - 1) * I.revenue m x + κ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
