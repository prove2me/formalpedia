-- Prove2me | Theorems.hex_94.hex_95.Thm_AutobidInapprox_seq_objectives_cumulative
-- name    : AutobidInapprox.seq_objectives_cumulative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:27:48.52716+00:00
-- url     : https://prove2.me/theorems/9495cd39-79b2-5311-b230-9828176f0a3c
-- title:
--   Sequence welfare and revenue as averages of cumulative values and payments
-- statement:
--   Let $(m^{(t)},x^{(t)})_{t\ge1}$ be a sequence of multipliers and allocations and $T\in\mathbb N$. With the cumulative value and payment of autobidder $i$ after $T$ rounds,
--
--   $$
--   V^{(T)}_i=\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}v_{ij},\qquad P^{(T)}_i=\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}p^{(t)}_{j},
--   $$
--
--   the average welfare and the average revenue of the sequence (p. 19) are
--
--   $$
--   \mathrm{Wel}=\frac1T\sum_{i\in N}V^{(T)}_i,\qquad \mathrm{Rev}=\frac1T\sum_{i\in N}P^{(T)}_i .
--   $$
--
--   This rewrites the sequence objectives in terms of the per-autobidder cumulative quantities that appear in the time-average RoS constraints (Definition 4.1, Item 4) and in the ratios $r^{(t)}_i$ of Definition 4.7. Summing the cumulative RoS deficits $P^{(T)}_i-V^{(T)}_i\le\beta T$ over $i$ then directly yields the bound $\mathrm{Rev}\le\mathrm{Wel}+|N|\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and sequence objectives (p. 19); cumulative quantities of Definition 4.7 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Sequence objectives via cumulative quantities** (Definition 4.1 and the cumulative quantities
of Definition 4.7, arXiv:2602.09110v1, pp. 19-21). The average welfare and the average revenue of a
sequence over `T` rounds are the averages of the autobidders' cumulative values and cumulative
payments: `Wel = (1/T) Σ_i V^{(T)}_i` and `Rev = (1/T) Σ_i P^{(T)}_i`. -/
theorem seq_objectives_cumulative {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqWelfare T x = (1 / (T : ℝ)) * ∑ i, I.cumValue x i T ∧
      I.seqRevenue T m x = (1 / (T : ℝ)) * ∑ i, I.cumPayment m x i T := by
  sorry

end AutobidInapprox
