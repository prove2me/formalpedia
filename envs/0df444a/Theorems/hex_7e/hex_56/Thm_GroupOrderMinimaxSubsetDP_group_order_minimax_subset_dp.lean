-- Prove2me | Theorems.hex_7e.hex_56.Thm_GroupOrderMinimaxSubsetDP_group_order_minimax_subset_dp
-- name    : GroupOrderMinimaxSubsetDP.group_order_minimax_subset_dp
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T14:48:31.742291+00:00
-- url     : https://prove2.me/theorems/7e5691ac-e2d7-5f5c-a0c3-e52c3fe0109f
-- title:
--   Optimal group ordering by minimax subset dynamic programming
-- statement:
--   Open candidate. Suppose g groups must each be placed exactly once without splitting. For every set S of already placed groups and every next group i, the internal-cut cost and the new between-group-cut cost are supplied and depend only on S and i. The actual subset dynamic program processes all bitmask states, minimizing over possible last groups the maximum of the preceding optimal peak and the next step's cut costs. Backtracking its stored predecessors returns an order with globally minimum peak. It evaluates at most g·2^g transitions; computing individual supplied cut costs, including any matrix-rank computations, is charged separately. This general transition-cost formulation covers a fixed-layer model when its costs have the stated set dependence; the historical summary does not specify the exact original cut-rank formula. It does not assert a general linear-circuit lower bound or a polynomial-time algorithm.
-- source:
--   Imported P-vs-NP progress/linear-circuits.md 2026-11-22 15:05; fixed GitLab commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7; original Slack report inaccessible during this submission.

import Definitions.hex_db.hex_ca.Def_Def_GroupOrderMinimaxSubsetDP

theorem GroupOrderMinimaxSubsetDP.group_order_minimax_subset_dp : GroupOrderMinimaxSubsetDP.FullClaim := by sorry
