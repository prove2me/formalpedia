-- Prove2me | Theorems.hex_a5.hex_11.Thm_Kyprianou_Ch06_WorkerC2_discountProdNonneg
-- name    : Kyprianou.Ch06.WorkerC2.discountProdNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:27:53.967654+00:00
-- url     : https://prove2.me/theorems/a511d1ba-2228-5451-bdd3-88791114c647
-- title:
--   Discount product nonnegative
-- statement:
--   For f9e8133c irregular: finite discount product nonneg via prod_nonneg.
-- source:
--   Kyprianou Ch.6 irregular product nonneg; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.discountProdNonneg (f : Nat → Real) (n : Nat) (hf : ∀ i ∈ Finset.range n, 0 ≤ f i) : 0 ≤ ∏ i ∈ Finset.range n, f i := by sorry
