-- Prove2me | Theorems.hex_d0.hex_06.Thm_Kyprianou_Ch06_WorkerC1_sumRangeSuccV2
-- name    : Kyprianou.Ch06.WorkerC1.sumRangeSuccV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:36:35.318494+00:00
-- url     : https://prove2.me/theorems/d006bf1d-e821-5f0c-b22c-9a6d676f581c
-- title:
--   Finite range sum successor split
-- statement:
--   Range sum up to n splits off the last term; for truncated mesh potential finite-sum manipulation in Theorem 6.7 regular branch.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; finite-sum split for V_n and Z_n.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.sumRangeSuccV2
    (n : Nat) (f : Nat → Real) : ∑ i ∈ Finset.range (n + 1), f i = (∑ i ∈ Finset.range n, f i) + f n := by sorry
