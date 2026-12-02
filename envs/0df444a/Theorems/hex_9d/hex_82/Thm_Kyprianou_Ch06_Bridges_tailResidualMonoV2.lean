-- Prove2me | Theorems.hex_9d.hex_82.Thm_Kyprianou_Ch06_Bridges_tailResidualMonoV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:08:47.19756+00:00
-- url     : https://prove2.me/theorems/9d82686b-3d5b-50df-9bc9-9648e4748b2a
-- title:
--   Residual lifetime is monotone in the local-time cut
-- statement:
--   When lifetime is finite, a later local-time cut leaves a smaller residual lifetime. This monotonicity is needed to order surviving events across increasing cuts in strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Monotonicity step for parent e7998f18.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailResidualMonoV2
    (life : WithTop NNReal) (s t : NNReal) (hst : s ≤ t) (h : life ≠ ⊤) :
    ((life.untopD 0 - t : NNReal) : WithTop NNReal) ≤ ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
  sorry
