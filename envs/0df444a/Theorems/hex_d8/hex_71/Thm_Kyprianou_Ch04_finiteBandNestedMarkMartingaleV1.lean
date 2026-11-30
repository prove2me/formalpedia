-- Prove2me | Theorems.hex_d8.hex_71.Thm_Kyprianou_Ch04_finiteBandNestedMarkMartingaleV1
-- name    : Kyprianou.Ch04.finiteBandNestedMarkMartingaleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:54:33.567016+00:00
-- url     : https://prove2.me/theorems/d871420b-dabb-51d4-a066-f024a0b5f181
-- title:
--   finiteBandNestedMarkMartingaleV1
-- statement:
--   At a fixed time, an increasing sequence of finite mark regions yields a martingale by disjoint-region independence and zero-mean compensated increments.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteBandNestedMarkMartingaleV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, ν (B i) < ⊤) (hi : ∀ i, Integrable (fun x : ℝ => x) (ν.restrict (B i)))
    (hm : Monotone B) (t : NNReal) :
    let D (B : Set ℝ) (w : Ω) := (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    ∃ G : Filtration ℕ inferInstance, Martingale (fun i => D (B i)) G P := by
  sorry
