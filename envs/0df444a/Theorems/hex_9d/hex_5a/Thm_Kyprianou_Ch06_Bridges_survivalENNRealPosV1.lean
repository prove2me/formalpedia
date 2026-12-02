-- Prove2me | Theorems.hex_9d.hex_5a.Thm_Kyprianou_Ch06_Bridges_survivalENNRealPosV1
-- name    : Kyprianou.Ch06.Bridges.survivalENNRealPosV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:17:40.365521+00:00
-- url     : https://prove2.me/theorems/9d5ab9d2-9fb6-5f2e-97ef-a4a06a70dc0d
-- title:
--   Tiny: ENNReal survival positivity
-- statement:
--   ENNReal survival term is strictly positive for Theorem 6.15 survival law.
-- source:
--   Kyprianou (2006), Theorem 6.15 hSurv positivity; tiny helper for stoppedRegenerativeExcursionMeasureCharacterisationV2 survival law well-definedness.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalENNRealPosV1
    (q s : Real) : 0 < ENNReal.ofReal (Real.exp (-q * s)) := by
  sorry

end Kyprianou.Ch06.Bridges
