-- Prove2me | Theorems.hex_8e.hex_5c.Thm_Kyprianou_Ch04_finiteBandNestedCompensatedAddV1
-- name    : Kyprianou.Ch04.finiteBandNestedCompensatedAddV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:54:31.888792+00:00
-- url     : https://prove2.me/theorems/8e5cadc6-aba4-558d-9abc-26bc3ffe2f1d
-- title:
--   finiteBandNestedCompensatedAddV1
-- statement:
--   Compensated Poisson integrals split over nested finite bands and their set differences.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteBandNestedCompensatedAddV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : A ⊆ B)
    (hf : ν B < ⊤) (hi : Integrable (fun x : ℝ => x) (ν.restrict B))
    (t : NNReal) :
    let D (B : Set ℝ) (w : Ω) := (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    D B =ᵐ[P] D A + D (B \ A) := by
  sorry
