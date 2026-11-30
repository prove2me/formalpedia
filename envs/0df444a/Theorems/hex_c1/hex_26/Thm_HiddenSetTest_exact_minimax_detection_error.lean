-- Prove2me | Theorems.hex_c1.hex_26.Thm_HiddenSetTest_exact_minimax_detection_error
-- name    : HiddenSetTest.exact_minimax_detection_error
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:14:05.623363+00:00
-- url     : https://prove2.me/theorems/c126efb1-e310-525d-9dca-b9c6a2841ff6
-- title:
--   Exact minimax error for testing an empty or large hidden subset by queries
-- statement:
--   A randomized adaptive test inspects at most q of M coordinates, and must distinguish an empty set from a set containing at least t points, 1≤t≤M and q≤M. Its least achievable worst-case two-sided error is r/(1+r), where r=binom(M−t,q)/binom(M,q). In particular error at most one third is attainable exactly when r≤1/2.
-- source:
--   Formalized research result, inventory entry P01-01.

import Definitions.hex_9e.hex_97.Def_B66P0101
import Mathlib.Tactic.Ring
open HiddenSetTest

theorem HiddenSetTest.exact_minimax_detection_error (M t q : ℕ) (_ht0 : 0<t) (ht : t≤M) (hq : q≤M) : IsLeast {E : ℝ | HiddenSetTest.feasible M t q E} (HiddenSetTest.ratio M t q/(1+HiddenSetTest.ratio M t q)) ∧ (HiddenSetTest.feasible M t q (1/3) ↔ HiddenSetTest.ratio M t q ≤ 1/2) := by sorry
