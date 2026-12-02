-- Prove2me | Theorems.hex_86.hex_7e.Thm_localTimeRegularOrIrregularCase
-- name    : localTimeRegularOrIrregularCase
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T13:26:21.663654+00:00
-- url     : https://prove2.me/theorems/867ed52a-a70e-55f9-ba80-aa7e14d419b8
-- title:
--   localTimeRegularOrIrregularCase
-- statement:
--   Automatically extracted helper theorem localTimeRegularOrIrregularCase from oversized parent candidate 373b8333613992d4bf52f82835fc5f110e9f6f8c8c4727ebc64ebe37fcc97a0c.
-- source:
--   candidate-decomposition:7bc227b4-a35b-5cf8-8f33-fab53ea87497:373b8333613992d4bf52f82835fc5f110e9f6f8c8c4727ebc64ebe37fcc97a0c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem localTimeRegularOrIrregularCase
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Set.Ici (0 : Real)) ∨
      IsIrregularFor P X 0 (Set.Ici (0 : Real)) := by sorry
