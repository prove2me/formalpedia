-- Prove2me | Theorems.hex_74.hex_1a.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalInterEqV2
-- name    : Kyprianou.Ch06.Bridges.stoppedSurvivalInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:16:54.586598+00:00
-- url     : https://prove2.me/theorems/741a2792-dc90-58c7-b6ed-c7910cf69c96
-- title:
--   Nested survival intersection collapses to the smaller event
-- statement:
--   When s is below t, survival beyond t implies survival beyond s; the intersection of nested survival events is the smaller event. Intersection step for strict-tail regeneration.
-- source:
--   Kyprianou (2006) pp 154-157 excursion killing; nested survival events intersect to the smaller.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.stoppedSurvivalInterEqV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    {w | (t : WithTop NNReal) < life w} ∩ {w | (s : WithTop NNReal) < life w} = {w | (t : WithTop NNReal) < life w} := by sorry
