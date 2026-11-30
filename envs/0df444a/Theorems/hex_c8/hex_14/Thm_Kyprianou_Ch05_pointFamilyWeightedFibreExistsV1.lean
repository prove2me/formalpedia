-- Prove2me | Theorems.hex_c8.hex_14.Thm_Kyprianou_Ch05_pointFamilyWeightedFibreExistsV1
-- name    : Kyprianou.Ch05.pointFamilyWeightedFibreExistsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:45:01.022392+00:00
-- url     : https://prove2.me/theorems/c81413bc-a3a5-520a-9703-e24f23ed4f21
-- title:
--   pointFamilyWeightedFibreExistsV1
-- statement:
--   Apply the generic point-family integration identity to the indicator of the positive-weight time fibre. Distinct active times isolate the unique mark, including zero weights; positive mass implies an active point.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate marked crossing.

import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.pointFamilyWeightedFibreExistsV1
    {Omega E : Type} [MeasurableSpace E] (K : ℕ → Omega → ℕ) (Z : ℕ → ℕ → Omega → ℝ × E)
    (q : E → ℝ) (hq : Measurable q)
    (w : Omega) (t : ℝ)
    (hpos : 0 < (∫⁻ z in {t} ×ˢ {y : E | 0 < q y}, ENNReal.ofReal (q z.2)
      ∂(poissonRandomMeasure K Z w)).toReal) :
    ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = t ∧ 0 < q (Z i.1 i.2 w).2 := by sorry
