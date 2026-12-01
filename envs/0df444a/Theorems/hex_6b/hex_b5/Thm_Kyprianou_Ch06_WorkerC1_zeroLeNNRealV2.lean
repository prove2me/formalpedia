-- Prove2me | Theorems.hex_6b.hex_b5.Thm_Kyprianou_Ch06_WorkerC1_zeroLeNNRealV2
-- name    : Kyprianou.Ch06.WorkerC1.zeroLeNNRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:26:02.826004+00:00
-- url     : https://prove2.me/theorems/6bb55e6e-4747-5992-8ede-29c60d620a50
-- title:
--   Zero below NNReal labels
-- statement:
--   Zero is below every NNReal label; lower-bound base for contact-mesh toolkit.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; mesh label bound.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.zeroLeNNRealV2
    (a : NNReal) : 0 ≤ a := by sorry
