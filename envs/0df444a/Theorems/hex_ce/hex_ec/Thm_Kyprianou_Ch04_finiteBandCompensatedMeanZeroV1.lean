-- Prove2me | Theorems.hex_ce.hex_ec.Thm_Kyprianou_Ch04_finiteBandCompensatedMeanZeroV1
-- name    : Kyprianou.Ch04.finiteBandCompensatedMeanZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:55:01.883157+00:00
-- url     : https://prove2.me/theorems/ceec87d1-dd5d-4629-9205-6b811305ccaf
-- title:
--   finiteBandCompensatedMeanZeroV1
-- statement:
--   A finite compensated band is integrable with mean zero, by the existing time martingale and its zero initial value.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteBandCompensatedMeanZeroV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hf : ν B < ⊤)
    (hi : Integrable (fun x : ℝ => x) (ν.restrict B)) (t : NNReal) :
    let D (B : Set ℝ) (w : Ω) := (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    Integrable (D B) P ∧ (∫ w, D B w ∂P) = 0 := by
  sorry
