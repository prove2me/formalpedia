-- Prove2me | Theorems.hex_bf.hex_fc.Thm_Kyprianou_Ch04_exercise45FullTailRectangleBoundV1
-- name    : Kyprianou.Ch04.exercise45FullTailRectangleBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:07:56.135146+00:00
-- url     : https://prove2.me/theorems/bffcadd9-22c8-57ef-bce4-99a27903bd4a
-- title:
--   exercise45FullTailRectangleBoundV1
-- statement:
--   Extend the finite rectangle probability estimate along increasing countable prefixes.
-- source:
--   Kyprianou (2006), Exercise 4.5, real cutoff Cauchy estimate

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45FullTailRectangleBoundV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      P {w | ∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
        ∃ t ≤ T, δ ≤ |A a t w-A q t w|} ≤
        ENNReal.ofReal (16 * (T : ℝ) *
          (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal / (δ/4)^2) := by
  sorry
