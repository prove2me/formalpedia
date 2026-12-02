-- Prove2me | Theorems.hex_cd.hex_6a.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalBoundOneV2
-- name    : Kyprianou.Ch06.Bridges.stoppedSurvivalBoundOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:59:34.68563+00:00
-- url     : https://prove2.me/theorems/cd6a5b45-7511-581d-a802-80ce60acfd19
-- title:
--   Stopped survival law with unit bound
-- statement:
--   The stopped survival law retains its exponential form and every survival probability is bounded by one. Normalisation and unit-bound step for the stopped characterisation.
-- source:
--   Kyprianou (2006) pp 154-157 stopped regenerative law; survival identity with unit bound.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.stoppedSurvivalBoundOneV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real)))) :
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real)))) ∧
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} ≤ 1) := by sorry
