-- Prove2me | Theorems.hex_ce.hex_0f.Thm_SimpleDynMech_allocation_totals
-- name    : SimpleDynMech.allocation_totals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:09.952623+00:00
-- url     : https://prove2.me/theorems/ce0f88ee-538b-5be1-a52a-a7f8ea698912
-- title:
--   Utility, revenue and sales as functions of allocations
-- statement:
--   In a measurable, incentive-compatible mechanism satisfying voluntary participation, write $Q_t$ for expected discounted service given presence in period $t$, and $S_t$ for the probability of eventual service. Then utility is the integral of $Q_t$ from zero to the buyer's value. In terms of the arriving generations, revenue and sales are given by
--   $$R=\sum_t\int(v Q_t(v)-U_t(v))f_t(v)\,d\mu,\qquad S=\sum_t\int S_t(v)f_t(v)\,d\mu\le T.$$
--   These identities express the objective and inventory constraint directly in terms of allocation probabilities.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, Lemma 2 (p. 13), proof of Theorems 1–2 (pp. 16–17), and Section 4 (eq. (5) and Claim 4, pp. 20–21).

import Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals
open SimpleDynMech Set

theorem SimpleDynMech.allocation_totals (m : Market) (M : Mechanism m) (ha : IsAEMeasurableMech M) (hi : IsIC M) (hp : IsVP M) :
    (∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, utility M t v = allocationUtility m M.r t v) ∧
    revenue M = allocationRevenue m M.r ∧ sold M = allocationSold m M.r ∧ sold M ≤ m.T := by sorry
