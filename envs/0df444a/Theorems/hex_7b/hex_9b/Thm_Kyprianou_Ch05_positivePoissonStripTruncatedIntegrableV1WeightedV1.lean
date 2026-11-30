-- Prove2me | Theorems.hex_7b.hex_9b.Thm_Kyprianou_Ch05_positivePoissonStripTruncatedIntegrableV1WeightedV1
-- name    : Kyprianou.Ch05.positivePoissonStripTruncatedIntegrableV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:11.020971+00:00
-- url     : https://prove2.me/theorems/7b9b0ba7-107f-59f1-b9d7-e4c0142e2494
-- title:
--   Weighted mark-space extension: positivePoissonStripTruncatedIntegrableV1
-- statement:
--   Positive weighted Poisson integral on an arbitrary measurable mark space, generalising positivePoissonStripTruncatedIntegrableV1.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, canonical joint jump representation.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePoissonStripTruncatedIntegrableV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    (Pi : Measure E) [SigmaFinite Pi]
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (s t : ℝ) :
    Integrable (fun z : ℝ × E => min (1 : ℝ)
      |(Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2) z|) ((volume : Measure ℝ).prod Pi) := by sorry
