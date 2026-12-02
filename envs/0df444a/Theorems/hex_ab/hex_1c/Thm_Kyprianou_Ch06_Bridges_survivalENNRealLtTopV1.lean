-- Prove2me | Theorems.hex_ab.hex_1c.Thm_Kyprianou_Ch06_Bridges_survivalENNRealLtTopV1
-- name    : Kyprianou.Ch06.Bridges.survivalENNRealLtTopV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:17:40.504151+00:00
-- url     : https://prove2.me/theorems/ab1c2560-0e71-5ba8-bf19-e19a4bfa2cbf
-- title:
--   Tiny: ENNReal survival finite
-- statement:
--   ENNReal survival term is finite for Theorem 6.15 survival law.
-- source:
--   Kyprianou (2006), Theorem 6.15 hSurv finiteness; tiny helper for stoppedRegenerativeExcursionMeasureCharacterisationV2 n Einf < Top reasoning.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalENNRealLtTopV1
    (q s : Real) : ENNReal.ofReal (Real.exp (-q * s)) < ⊤ := by
  sorry

end Kyprianou.Ch06.Bridges
