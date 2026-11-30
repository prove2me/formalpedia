-- Prove2me | Theorems.hex_c2.hex_21.Thm_Kyprianou_Ch05_positivePoissonStripRealIntegralV1WeightedV1
-- name    : Kyprianou.Ch05.positivePoissonStripRealIntegralV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:25.473487+00:00
-- url     : https://prove2.me/theorems/c2211ca5-d0e3-4e60-9c2a-e9c6f55cb350
-- title:
--   Weighted mark-space extension: positivePoissonStripRealIntegralV1
-- statement:
--   Positive weighted Poisson integral on an arbitrary measurable mark space, generalising positivePoissonStripRealIntegralV1.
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

theorem Kyprianou.Ch05.positivePoissonStripRealIntegralV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    (mu : Measure (ℝ × E)) (s t : ℝ) :
    (∫ z, (Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2) z ∂mu) =
      (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}), ENNReal.ofReal (q z.2) ∂mu).toReal := by sorry
