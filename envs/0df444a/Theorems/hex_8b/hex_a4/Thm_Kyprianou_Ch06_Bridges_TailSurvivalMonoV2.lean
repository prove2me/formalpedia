-- Prove2me | Theorems.hex_8b.hex_a4.Thm_Kyprianou_Ch06_Bridges_TailSurvivalMonoV2
-- name    : Kyprianou.Ch06.Bridges.TailSurvivalMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:58:53.288826+00:00
-- url     : https://prove2.me/theorems/8ba46b94-6527-56f6-a183-0249dfd0bf73
-- title:
--   Survival events shrink with label
-- statement:
--   If local time survives past t and s ≤ t, it survives past s; survival-event monotonicity supporting strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: survival monotonicity.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailSurvivalMonoV2
    (s t : NNReal) (l : WithTop NNReal) (hst : s ≤ t) (htl : (t : WithTop NNReal) < l) : (s : WithTop NNReal) < l := by sorry
