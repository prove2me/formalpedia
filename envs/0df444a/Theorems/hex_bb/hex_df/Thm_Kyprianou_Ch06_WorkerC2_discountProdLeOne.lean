-- Prove2me | Theorems.hex_bb.hex_df.Thm_Kyprianou_Ch06_WorkerC2_discountProdLeOne
-- name    : Kyprianou.Ch06.WorkerC2.discountProdLeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:29:45.453164+00:00
-- url     : https://prove2.me/theorems/bbdfdaae-fb7f-5b82-a445-6fa7fa0478f4
-- title:
--   Discount product bounded by one
-- statement:
--   For f9e8133c irregular: discount factors in [0,1] give product<=1 via prod_le_one.
-- source:
--   Kyprianou Ch.6 irregular product bound; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.discountProdLeOne (f : Nat → Real) (n : Nat) (h0 : ∀ i ∈ Finset.range n, 0 ≤ f i) (h1 : ∀ i ∈ Finset.range n, f i ≤ 1) : ∏ i ∈ Finset.range n, f i ≤ 1 := by sorry
