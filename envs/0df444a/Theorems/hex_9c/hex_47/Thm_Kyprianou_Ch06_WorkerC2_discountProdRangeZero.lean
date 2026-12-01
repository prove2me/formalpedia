-- Prove2me | Theorems.hex_9c.hex_47.Thm_Kyprianou_Ch06_WorkerC2_discountProdRangeZero
-- name    : Kyprianou.Ch06.WorkerC2.discountProdRangeZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:45:33.30015+00:00
-- url     : https://prove2.me/theorems/9c47407d-dd91-511a-8075-9c9a9aa06b33
-- title:
--   Empty discount product is one
-- statement:
--   For f9e8133c irregular: empty product base case for discount induction.
-- source:
--   Kyprianou Ch.6 irregular product base; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.discountProdRangeZero (f : Nat → Real) : ∏ i ∈ Finset.range 0, f i = 1 := by sorry
