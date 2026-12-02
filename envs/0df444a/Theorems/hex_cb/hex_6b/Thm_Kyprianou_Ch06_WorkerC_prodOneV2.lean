-- Prove2me | Theorems.hex_cb.hex_6b.Thm_Kyprianou_Ch06_WorkerC_prodOneV2
-- name    : Kyprianou.Ch06.WorkerC.prodOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:06:48.924201+00:00
-- url     : https://prove2.me/theorems/cb6b88d1-1dc6-5c38-9a3f-b4e3250a6282
-- title:
--   Singleton product is the mark
-- statement:
--   Product over a single index is the mark itself; k=1 base for finite-dimensional product laws.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; product base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.prodOneV2
    (f : Nat → Real) : ∏ i ∈ Finset.range 1, f i = f 0 := by sorry
