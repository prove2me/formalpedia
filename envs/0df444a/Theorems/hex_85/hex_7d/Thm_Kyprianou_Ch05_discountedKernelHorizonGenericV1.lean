-- Prove2me | Theorems.hex_85.hex_7d.Thm_Kyprianou_Ch05_discountedKernelHorizonGenericV1
-- name    : Kyprianou.Ch05.discountedKernelHorizonGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:59:37.742545+00:00
-- url     : https://prove2.me/theorems/857d3183-e32d-504b-9d0a-8257b792c013
-- title:
--   discountedKernelHorizonGenericV1
-- statement:
--   A discounted kernel on any measurable state space has the same occupation limit.
-- source:
--   Kyprianou (2006), Exercise 5.4, equation (S.8).

import Mathlib
import Theorems.hex_26.hex_25.Thm_Kyprianou_Ch05_nonnegativeKernelHorizonExhaustionV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedKernelHorizonGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (V X : NNReal → Omega → E)
    (hV : Measurable (Function.uncurry V))
    (hX : ∀ t, Measurable (X t))
    (he : ∀ t : NNReal, 0 < t → V t =ᵐ[Q] X t)
    (f : E → ENNReal) (hf : Measurable f) (eta : ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
      if 0 < t then ENNReal.ofReal (Real.exp (-eta*t)) * f (V t.toNNReal w) else 0
        ∂volume ∂Q) atTop
      (nhds (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-eta*t)) *
        (∫⁻ v, f v ∂(Q.map (X t.toNNReal))) ∂volume)) := by sorry
