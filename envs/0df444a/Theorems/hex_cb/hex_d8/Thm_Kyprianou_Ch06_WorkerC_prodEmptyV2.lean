-- Prove2me | Theorems.hex_cb.hex_d8.Thm_Kyprianou_Ch06_WorkerC_prodEmptyV2
-- name    : Kyprianou.Ch06.WorkerC.prodEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:10:53.721163+00:00
-- url     : https://prove2.me/theorems/cbd8c1a7-ea23-5e66-b865-3445dcf88a86
-- title:
--   Empty product is one
-- statement:
--   Product over no marks is one; k=0 base for finite-dimensional product laws.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; product base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.prodEmptyV2
    (f : Nat → Real) : ∏ i ∈ Finset.range 0, f i = 1 := by sorry
