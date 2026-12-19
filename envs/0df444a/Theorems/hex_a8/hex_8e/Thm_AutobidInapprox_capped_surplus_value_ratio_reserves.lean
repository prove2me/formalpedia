-- Prove2me | Theorems.hex_a8.hex_8e.Thm_AutobidInapprox_capped_surplus_value_ratio_reserves
-- name    : AutobidInapprox.capped_surplus_value_ratio_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:10:02.565719+00:00
-- url     : https://prove2.me/theorems/a88ef76a-987c-5ac4-830c-33ffb773a364
-- title:
--   Value-ratio capped-surplus bounds with reserves and signals (full allocation)
-- statement:
--   This result gives the value-ratio forms of the capped-surplus bounds for autobidding equilibria with arbitrary reserve prices and signals.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). Suppose every item is fully allocated and the positive values on each item are within a factor $\rho\ge1$ of each other. Let
--
--   $$
--   \mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})
--   $$
--
--   be the surplus of the autobidders at the cap. Then
--
--   $$
--   \rho\,\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1)\,\mathrm{Wel}(x)
--   \qquad\text{and}\qquad
--   \rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Rev}(x)+\rho\,\mathrm{cs}.
--   $$
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio capped-surplus bounds with arbitrary reserve prices and signals** (Definition 2.1,
p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an autobidding
equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with nonnegative
values whose positive values on each item are within a factor `ρ ≥ 1` of each other, and suppose every item is fully allocated. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij})`,
`ρ · OPT + (ρ - 1) cs ≤ (2ρ - 1) Wel(x)` and `ρ · OPT ≤ (2ρ - 1) Rev(x) + ρ cs`. -/
theorem capped_surplus_value_ratio_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * ρ - 1) * I.welfare x ∧
    ρ * I.optAllocWelfare ≤ (2 * ρ - 1) * I.revenue m x + ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
