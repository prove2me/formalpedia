-- Prove2me | Theorems.hex_95.hex_70.Thm_Kyprianou_Ch06_WorkerC2_divergentStrictContactsCover
-- name    : Kyprianou.Ch06.WorkerC2.divergentStrictContactsCover
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:27:39.317996+00:00
-- url     : https://prove2.me/theorems/95701006-269e-5097-9bcf-4496b2d3fb2b
-- title:
--   Divergent chronological strict contact sequence forces local finiteness
-- statement:
--   If the successive strict contact infima starting at zero eventually exceed every finite time, then each bounded interval contains only finitely many strictly positive contacts.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii).

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.divergentStrictContactsCover (C : Set NNReal) (T : Nat → WithTop NNReal)
    (h0 : T 0 = 0)
    (hNext : ∀ n, T (n+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | T n < (r : WithTop NNReal) ∧ r ∈ C}))
    (hDiverge : ∀ t : NNReal, ∃ n, (t : WithTop NNReal) < T n) :
    ∀ t, (C ∩ Ioc 0 t).Finite := by
  sorry
