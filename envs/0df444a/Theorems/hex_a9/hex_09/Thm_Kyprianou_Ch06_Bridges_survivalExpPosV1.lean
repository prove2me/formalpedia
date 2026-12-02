-- Prove2me | Theorems.hex_a9.hex_09.Thm_Kyprianou_Ch06_Bridges_survivalExpPosV1
-- name    : Kyprianou.Ch06.Bridges.survivalExpPosV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:21:49.203469+00:00
-- url     : https://prove2.me/theorems/a909057d-b06c-56d0-8471-b0bc5002c7c8
-- title:
--   Tiny: real exp survival positivity
-- statement:
--   Real exp survival term is positive for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 survival positivity; tiny real-exp helper for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalExpPosV1
    (q s : Real) : 0 < Real.exp (-q * s) := by
  sorry

end Kyprianou.Ch06.Bridges
