-- Prove2me | Theorems.hex_5e.hex_3e.Thm_Kyprianou_Ch02_markedIntegralLeftJumpIdentityV1
-- name    : Kyprianou.Ch02.markedIntegralLeftJumpIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T22:55:57.942042+00:00
-- url     : https://prove2.me/theorems/5e3ef8bd-1764-47ea-bd33-00471dccd48c
-- title:
--   markedIntegralLeftJumpIdentity
-- statement:
--   markedIntegralLeftJumpIdentity
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.1

import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem markedIntegralLeftJumpIdentityV1
    (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hsmall : ∀ x ∈ A, |x| < 1) (t : ℝ≥0) (ht : 0 < t)
    (hfin : μ (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) < ⊤) :
    (∫ z in Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A, z.2 ∂μ) -
      (∫ z in Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A, z.2 ∂μ) =
      ∫ z in {(t : ℝ)} ×ˢ A, z.2 ∂μ := by sorry
end Kyprianou.Ch02
