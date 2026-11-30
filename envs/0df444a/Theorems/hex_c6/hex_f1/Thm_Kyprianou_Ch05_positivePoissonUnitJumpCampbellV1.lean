-- Prove2me | Theorems.hex_c6.hex_f1.Thm_Kyprianou_Ch05_positivePoissonUnitJumpCampbellV1
-- name    : Kyprianou.Ch05.positivePoissonUnitJumpCampbellV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:14:58.590214+00:00
-- url     : https://prove2.me/theorems/c6f1dacb-dd3f-4eb4-8a04-7fc35c826842
-- title:
--   Unit strip Poisson jump mass has Levy first moment
-- statement:
--   Unit strip Poisson jump mass has Levy first moment
-- source:
--   Kyprianou (2006), Theorem 5.7 and solution to Exercise 5.1; canonical Poisson first moment.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePoissonUnitJumpCampbellV1
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure Real) [SigmaFinite Pi]
    (K : Nat → Lambda → Nat) (Z : Nat → Nat → Lambda → Real × Real)
    (hd : IsPoissonPointFamily K Z ((volume : Measure Real).prod Pi) Q) :
    (∫⁻ w, (∫⁻ z in Ioc (0 : Real) 1 ×ˢ Ioi (0 : Real),
      ENNReal.ofReal z.2 ∂(poissonRandomMeasure K Z w)) ∂Q) =
      ∫⁻ z in Ioi (0 : Real), ENNReal.ofReal z ∂Pi := by sorry
