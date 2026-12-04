-- Prove2me | Theorems.hex_c3.hex_e3.Thm_Kyprianou_Ch07_noncompoundOriginVisitsImplyAllPointVisitsV2
-- name    : Kyprianou.Ch07.noncompoundOriginVisitsImplyAllPointVisitsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:58:47.915229+00:00
-- url     : https://prove2.me/theorems/c3e35947-490a-5716-8b45-ac9732adddbe
-- title:
--   Kyprianou.Ch07.noncompoundOriginVisitsImplyAllPointVisitsV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.noncompoundOriginVisitsImplyAllPointVisitsV2 from oversized parent candidate a64dc0984304a081069fb238879992a659342eebe64fb7f00c10fd68cf482aec.
-- source:
--   candidate-decomposition:f3bc318d-4073-452a-9a52-38d15b21941c:a64dc0984304a081069fb238879992a659342eebe64fb7f00c10fd68cf482aec

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem Kyprianou.Ch07.noncompoundOriginVisitsImplyAllPointVisitsV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (h0 : ∀ᵐ w ∂P, ∀ a : Real, 0 < a →
        ∀ T : NNReal, ∃ t ≥ T, |X t w| < a) :
    ∀ x : Real, ∀ᵐ w ∂P, ∀ epsilon : Real, 0 < epsilon →
        ∀ T : NNReal, ∃ t ≥ T, |X t w - x| < epsilon := by sorry
