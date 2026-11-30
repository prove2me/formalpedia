-- Prove2me | Theorems.hex_75.hex_4e.Thm_Kyprianou_Ch05_positivePoissonStripCharacteristicV1WeightedV1
-- name    : Kyprianou.Ch05.positivePoissonStripCharacteristicV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:29.98802+00:00
-- url     : https://prove2.me/theorems/754e1f21-df67-44ed-88a1-9a79cb25383f
-- title:
--   Weighted mark-space extension: positivePoissonStripCharacteristicV1
-- statement:
--   Positive weighted Poisson integral on an arbitrary measurable mark space, generalising positivePoissonStripCharacteristicV1.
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

theorem Kyprianou.Ch05.positivePoissonStripCharacteristicV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (s t u : ℝ) (hst : s ≤ t) :
    charFun (Q.map (fun w => (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal)) u =
      Complex.exp (((t-s : ℝ) : ℂ) * ∫ y in ({y : E | 0 < q y}),
        (Complex.exp (Complex.I * ((u*q y : ℝ) : ℂ)) - 1) ∂Pi) := by sorry
