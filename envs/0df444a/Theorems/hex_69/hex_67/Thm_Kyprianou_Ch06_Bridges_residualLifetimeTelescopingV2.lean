-- Prove2me | Theorems.hex_69.hex_67.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTelescopingV2
-- name    : Kyprianou.Ch06.Bridges.residualLifetimeTelescopingV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:59:59.080353+00:00
-- url     : https://prove2.me/theorems/6967ae26-3c41-5015-bf78-ef961561e691
-- title:
--   Residual lifetime telescoping across successive local-time cuts
-- statement:
--   Residual local-time lifetime after successive cuts s then t equals residual after the combined cut s+t, when lifetime is finite. This telescoping identity is the exact arithmetic needed to iterate strict-tail regeneration at two surviving local-time levels.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Arithmetic step isolating WithTop NNReal residual telescoping for parent e7998f18.

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.residualLifetimeTelescopingV2
    (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤) :
    ((((life.untopD 0 - s : NNReal) : WithTop NNReal).untopD 0 - t : NNReal) : WithTop NNReal) =
      ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) := by
  sorry
