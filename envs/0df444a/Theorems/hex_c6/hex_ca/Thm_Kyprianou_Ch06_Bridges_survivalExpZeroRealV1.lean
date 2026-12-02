-- Prove2me | Theorems.hex_c6.hex_ca.Thm_Kyprianou_Ch06_Bridges_survivalExpZeroRealV1
-- name    : Kyprianou.Ch06.Bridges.survivalExpZeroRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:21:49.335199+00:00
-- url     : https://prove2.me/theorems/c6cacf0e-610b-5ba8-abee-53766c67738e
-- title:
--   Tiny: real exp zero-rate is one
-- statement:
--   Real zero-rate survival is one for Theorem 6.15 q=0 branch.
-- source:
--   Kyprianou (2006), Theorem 6.15 q=0 branch; tiny real-exp helper for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalExpZeroRealV1
    (s : Real) : Real.exp (-(0 : Real) * s) = 1 := by
  sorry

end Kyprianou.Ch06.Bridges
