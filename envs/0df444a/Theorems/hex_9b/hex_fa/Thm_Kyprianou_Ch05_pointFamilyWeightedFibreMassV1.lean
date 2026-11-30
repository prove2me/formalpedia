-- Prove2me | Theorems.hex_9b.hex_fa.Thm_Kyprianou_Ch05_pointFamilyWeightedFibreMassV1
-- name    : Kyprianou.Ch05.pointFamilyWeightedFibreMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:45:06.754443+00:00
-- url     : https://prove2.me/theorems/9bfaaebc-198e-53ec-b134-fe862f77de34
-- title:
--   pointFamilyWeightedFibreMassV1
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

theorem Kyprianou.Ch05.pointFamilyWeightedFibreMassV1
    {Omega E : Type} [MeasurableSpace E] (K : ℕ → Omega → ℕ) (Z : ℕ → ℕ → Omega → ℝ × E)
    (q : E → ℝ) (hq : Measurable q)
    (w : Omega)
    (hinj : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (i : ℕ × ℕ) (hi : i.2 < K i.1 w) :
    (∫⁻ z in {(Z i.1 i.2 w).1} ×ˢ {y : E | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) =
      ENNReal.ofReal (q (Z i.1 i.2 w).2) := by sorry
