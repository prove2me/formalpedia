-- Prove2me | Theorems.hex_c9.hex_c8.Thm_Kyprianou_Ch04_exercise45CanonicalPureJumpCutoffWitnessV1
-- name    : Kyprianou.Ch04.exercise45CanonicalPureJumpCutoffWitnessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:40:02.450676+00:00
-- url     : https://prove2.me/theorems/c9c8ace7-5b46-45cb-8ceb-10f0c2b68898
-- title:
--   Canonical pure-jump Lévy model with a physical cutoff subsequence
-- statement:
--   Construct a canonical zero-Gaussian Levy model of the specified characteristic triple on some probability space, with an explicit deterministic sequence of positive cutoffs whose actual path jump sums with compensation converge almost surely at the specified time.
-- source:
--   Kyprianou Chapter 2 Levy-Ito construction and Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

namespace Kyprianou.Ch04
theorem exercise45CanonicalPureJumpCutoffWitnessV1
    (triplet : LevyKhintchineTriple) (hNoGaussian : triplet.gaussianVariance = 0)
    (T : NNReal) :
    ∃ (Λ : Type) (m : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := m
      ∃ (Q : Measure Λ) (Z L : NNReal → Λ → ℝ) (e : ℕ → ℝ),
        IsProbabilityMeasure Q ∧ IsLevyProcess Z Q ∧
        (∀ t : NNReal, ∀ ξ : ℝ, charFun (Q.map (Z t)) ξ =
          Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent triplet ξ)) ∧
        (∀ n, 0 < e n) ∧ Tendsto e atTop (nhdsWithin (0 : ℝ) (Ioi 0)) ∧
        (∀ᵐ w ∂Q, ∀ t : NNReal, 0 < t →
          Tendsto (fun u => Z u w) (nhdsWithin t (Iio t)) (nhds (L t w))) ∧
        (∀ᵐ w ∂Q,
          let μ := Kyprianou.Ch04.pathJumpMeasure Z L w
          IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) μ ∧
          (∀ n, IntegrableOn Prod.snd
            (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e n < |x| ∧ |x| < 1}) μ) ∧
          Tendsto (fun n => triplet.drift * (T : ℝ) +
            (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂μ) +
            (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e n < |x| ∧ |x| < 1}, z.2 ∂μ) -
            (T : ℝ) * ∫ x in {x : ℝ | e n < |x| ∧ |x| < 1}, x ∂triplet.levyMeasure)
            atTop (nhds (Z T w))) := by
  sorry
end Kyprianou.Ch04
