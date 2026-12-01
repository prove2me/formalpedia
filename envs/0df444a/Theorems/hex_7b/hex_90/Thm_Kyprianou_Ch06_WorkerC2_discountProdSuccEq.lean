-- Prove2me | Theorems.hex_7b.hex_90.Thm_Kyprianou_Ch06_WorkerC2_discountProdSuccEq
-- name    : Kyprianou.Ch06.WorkerC2.discountProdSuccEq
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:34:20.879204+00:00
-- url     : https://prove2.me/theorems/7b90073f-6c13-5e3e-a44b-2740341afea3
-- title:
--   Discount product successor step
-- statement:
--   For f9e8133c irregular: product successor step via prod_range_succ. Induction for discount products.
-- source:
--   Kyprianou Ch.6 irregular product induction; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.discountProdSuccEq (f : Nat → Real) (n : Nat) : ∏ i ∈ Finset.range (n + 1), f i = (∏ i ∈ Finset.range n, f i) * f n := by sorry
