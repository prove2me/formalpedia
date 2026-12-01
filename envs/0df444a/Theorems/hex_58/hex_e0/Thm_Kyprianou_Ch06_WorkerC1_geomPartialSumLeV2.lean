-- Prove2me | Theorems.hex_58.hex_e0.Thm_Kyprianou_Ch06_WorkerC1_geomPartialSumLeV2
-- name    : Kyprianou.Ch06.WorkerC1.geomPartialSumLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:49:48.591665+00:00
-- url     : https://prove2.me/theorems/58e0bf07-505f-5737-9ddc-4dbe52e0d153
-- title:
--   Geometric partial sum envelope
-- statement:
--   Truncated geometric sums scaled by (1-q) stay below 1; gives uniform envelope for discounted contact potentials.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal envelope.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.geomPartialSumLeV2
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) : (1 - q) * ∑ i ∈ Finset.range n, q ^ i ≤ 1 := by sorry
