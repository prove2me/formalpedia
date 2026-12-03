-- Prove2me | Theorems.hex_ce.hex_06.Thm_shiftedTailLocalTimeSupV4
-- name    : shiftedTailLocalTimeSupV4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:12:22.284997+00:00
-- url     : https://prove2.me/theorems/ce060c8b-d12e-5c7e-83c9-7cdebb9207b0
-- title:
--   shiftedTailLocalTimeSupV4
-- statement:
--   Automatically extracted helper theorem shiftedTailLocalTimeSupV4 from oversized parent candidate 8b30b1691e518e9d79c8f74219196532cc1a942a3597b60d8ef4634128528077.
-- source:
--   candidate-decomposition:b01997c1-c871-5a43-9df1-b3553cc194bc:8b30b1691e518e9d79c8f74219196532cc1a942a3597b60d8ef4634128528077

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

theorem shiftedTailLocalTimeSupV4
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s T : NNReal) (w : Omega)
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hSurvives : (s : WithTop NNReal) < totalLocalTimeV2 L w)
    (hAtLevel : L T w = s)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s) :
    totalLocalTimeV2 (fun u (_ : Unit) => L (T + u) w - L T w) () =
      (if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)) := by sorry
