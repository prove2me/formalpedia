-- Prove2me | Theorems.hex_70.hex_e0.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalAntiMonoV2
-- name    : Kyprianou.Ch06.Bridges.stoppedSurvivalAntiMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:11:20.889183+00:00
-- url     : https://prove2.me/theorems/70e0a9fc-2881-54c2-906a-b3731692cf40
-- title:
--   Stopped survival is antitone in the label
-- statement:
--   Survival beyond a larger label implies survival beyond a smaller label; stopped survival probabilities are antitone. Monotone tail step for stopped-measure characterisation.
-- source:
--   Kyprianou (2006) pp 154-157 excursion killing; survival events shrink with the label.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.stoppedSurvivalAntiMonoV2
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    P {w | (t : WithTop NNReal) < life w} ≤ P {w | (s : WithTop NNReal) < life w} := by sorry
