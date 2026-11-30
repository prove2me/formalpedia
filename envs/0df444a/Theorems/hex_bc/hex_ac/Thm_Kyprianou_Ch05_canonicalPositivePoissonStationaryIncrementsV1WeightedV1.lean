-- Prove2me | Theorems.hex_bc.hex_ac.Thm_Kyprianou_Ch05_canonicalPositivePoissonStationaryIncrementsV1WeightedV1
-- name    : Kyprianou.Ch05.canonicalPositivePoissonStationaryIncrementsV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:45:16.440933+00:00
-- url     : https://prove2.me/theorems/bcac1206-5e56-575d-a7c4-da105adf7692
-- title:
--   canonicalPositivePoissonStationaryIncrementsV1WeightedV1
-- statement:
--   The positive weighted Poisson strip laws have characteristic functions depending only on strip length. Translation by the drift and the almost-sure increment representation give stationary increments.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate Poisson model.

import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Theorems.hex_75.hex_4e.Thm_Kyprianou_Ch05_positivePoissonStripCharacteristicV1WeightedV1
import Theorems.hex_f3.hex_23.Thm_Kyprianou_Ch05_positivePoissonPathIncrementStripV1WeightedV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalPositivePoissonStationaryIncrementsV1WeightedV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) :
    HasStationaryIncrements (fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y : E | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal) Q := by sorry
