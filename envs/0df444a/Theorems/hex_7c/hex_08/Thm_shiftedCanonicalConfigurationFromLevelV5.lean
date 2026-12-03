-- Prove2me | Theorems.hex_7c.hex_08.Thm_shiftedCanonicalConfigurationFromLevelV5
-- name    : shiftedCanonicalConfigurationFromLevelV5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T06:30:51.851973+00:00
-- url     : https://prove2.me/theorems/7c0882d9-5602-5690-a15c-08f1646b4df8
-- title:
--   shiftedCanonicalConfigurationFromLevelV5
-- statement:
--   Automatically extracted helper theorem shiftedCanonicalConfigurationFromLevelV5 from oversized parent candidate b298778edaa03cc5d27a3287ec00e079664b2f4f7fc0eef521f6c9a783ee156f.
-- source:
--   candidate-decomposition:10e2957e-3b13-5401-af88-6d07cd1458f4:b298778edaa03cc5d27a3287ec00e079664b2f4f7fc0eef521f6c9a783ee156f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

theorem shiftedCanonicalConfigurationFromLevelV5
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (w : Omega) (s T : NNReal)
    (hCont : Continuous (fun t : NNReal => L t w))
    (hMono : Monotone (fun t : NNReal => L t w))
    (hSupport : HasLocalTimeSupportAtMaximum X L w)
    (hAtLevel : L T w = s) :
    (canonicalStateFromTripleV3
      (ShiftedLocalTimeTriple X L (fun _ => (T : WithTop NNReal)) w)).2.2 =
    (((preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1}).map
        (fun a => (a.1 - s, a.2))) := by sorry
