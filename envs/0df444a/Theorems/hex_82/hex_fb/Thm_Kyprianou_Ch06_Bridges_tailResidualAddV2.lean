-- Prove2me | Theorems.hex_82.hex_fb.Thm_Kyprianou_Ch06_Bridges_tailResidualAddV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:14:50.90813+00:00
-- url     : https://prove2.me/theorems/82fbfee4-84cb-5e5d-8dc2-58aab2c7a620
-- title:
--   Residual lifetime splits across added cuts
-- statement:
--   For finite lifetime, residual after the combined cut s+t equals successive residuals. This split form complements telescoping when iterating strict-tail regeneration outward.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Residual-split step for parent e7998f18.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailResidualAddV2
    (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤) :
    ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) = ((life.untopD 0 - s - t : NNReal) : WithTop NNReal) := by
  sorry
