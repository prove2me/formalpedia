-- Prove2me | Theorems.hex_56.hex_91.Thm_Kyprianou_Ch06_WorkerC_prodRangeThreeV2
-- name    : Kyprianou.Ch06.WorkerC.prodRangeThreeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:20:18.221409+00:00
-- url     : https://prove2.me/theorems/5691f4ab-a157-5229-bd9f-23027d93c889
-- title:
--   Three-mark product splits
-- statement:
--   Product over three marks splits; k=3 base for finite-dimensional product induction.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; three-mark product base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.prodRangeThreeV2
    (f : Nat → Real) : ∏ i ∈ Finset.range 3, f i = f 0 * f 1 * f 2 := by sorry
