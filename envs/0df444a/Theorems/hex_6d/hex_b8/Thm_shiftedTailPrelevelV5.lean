-- Prove2me | Theorems.hex_6d.hex_b8.Thm_shiftedTailPrelevelV5
-- name    : shiftedTailPrelevelV5
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:38:47.553302+00:00
-- url     : https://prove2.me/theorems/6db85925-cb1b-5fe3-baa5-044f56391d97
-- title:
--   shiftedTailPrelevelV5
-- statement:
--   Automatically extracted helper theorem shiftedTailPrelevelV5 from oversized parent candidate 2bda8b90069d68ea4775bd50acec97928d23acfecce1deae60c90a1ef69981c8.
-- source:
--   candidate-decomposition:042e9321-2799-552d-8725-4e1bbd09eb4c:2bda8b90069d68ea4775bd50acec97928d23acfecce1deae60c90a1ef69981c8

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

theorem shiftedTailPrelevelV5
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hFinite : excursionInverseClockV2 L s w ≠ ⊤) :
    ∀ t : NNReal, t < (excursionInverseClockV2 L s w).untopD 0 →
      L t w ≤ s := by sorry
