-- Prove2me | Theorems.hex_82.hex_4f.Thm_Kyprianou_Ch06_Bridges_TailCoeStrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.TailCoeStrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:53:42.846989+00:00
-- url     : https://prove2.me/theorems/824f06a2-d26e-543d-a887-625f57c4fab0
-- title:
--   Local-time coercions preserve strict order
-- statement:
--   Coercing local-time labels to WithTop preserves strict order; supports strict survival events for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: strict coercion monotonicity.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailCoeStrictMonoV2
    (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by sorry
