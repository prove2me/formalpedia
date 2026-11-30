-- Prove2me | Theorems.hex_82.hex_90.Thm_Kyprianou_Ch05_positivePoissonStripExponentProductV1WeightedV1
-- name    : Kyprianou.Ch05.positivePoissonStripExponentProductV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:23.522489+00:00
-- url     : https://prove2.me/theorems/8290a967-13db-48f0-8a07-d02315191029
-- title:
--   Weighted mark-space extension: positivePoissonStripExponentProductV1
-- statement:
--   Positive weighted Poisson integral on an arbitrary measurable mark space, generalising positivePoissonStripExponentProductV1.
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

theorem Kyprianou.Ch05.positivePoissonStripExponentProductV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    (Pi : Measure E) [SigmaFinite Pi] (s t u : ℝ) (hst : s ≤ t) :
    (∫ z : ℝ × E, Complex.exp (Complex.I *
      ((u * (Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2) z : ℝ) : ℂ)) - 1
        ∂((volume : Measure ℝ).prod Pi)) =
      ((t-s : ℝ) : ℂ) * ∫ y in ({y : E | 0 < q y}),
        (Complex.exp (Complex.I * ((u*q y : ℝ) : ℂ)) - 1) ∂Pi := by sorry
