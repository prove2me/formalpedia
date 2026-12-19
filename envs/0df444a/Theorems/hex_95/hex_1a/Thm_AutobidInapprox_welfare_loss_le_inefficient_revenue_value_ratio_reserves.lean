-- Prove2me | Theorems.hex_95.hex_1a.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_value_ratio_reserves
-- name    : AutobidInapprox.welfare_loss_le_inefficient_revenue_value_ratio_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:44:43.790628+00:00
-- url     : https://prove2.me/theorems/951a5ed7-b849-5903-b793-9dd23f8ddb46
-- title:
--   With reserves and signals: $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\cdot$ revenue on inefficient pairs
-- statement:
--   This result bounds the welfare loss of an autobidding equilibrium by the revenue on inefficiently allocated pairs, refined by the value ratio, in the presence of reserve prices and signals.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). The price $p_{ij}$ is the larger of the effective reserve and the highest competing bid. Suppose every item is fully allocated ($\sum_ix_{ij}=1$), and that the positive values on each item are within a factor $\rho\ge1$ of each other. Then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\rho-1)\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{ij}\,p_{ij}.
--   $$
--
--   Reserves and signals can only raise prices, so the no-reserve bound carries over once every item is sold.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio welfare loss is bounded by the revenue on inefficient pairs, with reserve prices
and signals** (Definition 2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1,
with the argument of Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be
an autobidding equilibrium, with arbitrary item reserve prices and bidder signals, on an instance
with nonnegative values whose positive values on each item are within a factor `ρ ≥ 1` of each
other, and suppose every item is fully allocated. Then
`ρ (OPT - Wel(x)) ≤ (ρ - 1) Σ_{(i,j) : v_{ij} < max_{i'} v_{i'j}} x_{ij} p_{ij}`. -/
theorem welfare_loss_le_inefficient_revenue_value_ratio_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  sorry

end AutobidInapprox
