-- Prove2me | Theorems.hex_a7.hex_48.Thm_Kyprianou_Ch06_WorkerC1_meshCoeffUniformSmallV2
-- name    : Kyprianou.Ch06.WorkerC1.meshCoeffUniformSmallV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:58:50.331847+00:00
-- url     : https://prove2.me/theorems/a748008c-c1d3-58f9-a0b3-883978043c19
-- title:
--   Pairwise mesh residual is uniformly small
-- statement:
--   Eventually-small mesh sizes give uniformly eventually-small pairwise sums; residual coefficient vanishes as meshes refine, in epsilon form.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; residual estimate.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.meshCoeffUniformSmallV2
    (c : Nat → NNReal)
    (h : ∀ ε : Real, 0 < ε → ∃ N, ∀ n, N ≤ n → (c n : Real) < ε)
    (ε : Real) (hε : 0 < ε) :
    ∃ N, ∀ n m, N ≤ n → N ≤ m → (c n : Real) + c m < ε := by sorry
