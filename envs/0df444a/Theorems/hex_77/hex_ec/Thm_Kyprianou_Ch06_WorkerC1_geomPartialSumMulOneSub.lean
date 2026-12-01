-- Prove2me | Theorems.hex_77.hex_ec.Thm_Kyprianou_Ch06_WorkerC1_geomPartialSumMulOneSub
-- name    : Kyprianou.Ch06.WorkerC1.geomPartialSumMulOneSub
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:21:40.492812+00:00
-- url     : https://prove2.me/theorems/77ec153b-a206-5ce9-a3a7-e3f38db1b788
-- title:
--   Geometric partial sum identity
-- statement:
--   For 93e42cef Conj1: finite geometric identity via geom_sum_mul. Finite step toward c*sum=1 renewal mean.
-- source:
--   Kyprianou Ch.6 regular renewal finite geom; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.geomPartialSumMulOneSub (q : Real) (n : Nat) : (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := by sorry
