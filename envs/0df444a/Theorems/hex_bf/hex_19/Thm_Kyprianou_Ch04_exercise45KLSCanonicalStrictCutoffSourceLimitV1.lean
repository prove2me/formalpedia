-- Prove2me | Theorems.hex_bf.hex_19.Thm_Kyprianou_Ch04_exercise45KLSCanonicalStrictCutoffSourceLimitV1
-- name    : Kyprianou.Ch04.exercise45KLSCanonicalStrictCutoffSourceLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:31:25.243998+00:00
-- url     : https://prove2.me/theorems/bf19cd13-43c4-4959-8631-e75d87b49617
-- title:
--   Canonical KLS strict cutoff convergence from the uniform closed cutoff approximation
-- statement:
--   A deterministic strict-cutoff sequence has the same almost sure fixed-time limit as the closed-cutoff source representation. Use the full small-band cutoff limit and left continuity to the closed threshold, or select deterministic approximations from below in probability.
-- source:
--   Kyprianou Chapter 2 and Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Function

namespace Kyprianou.Ch04
theorem exercise45KLSCanonicalStrictCutoffSourceLimitV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (b : ℝ) (T : NNReal)
    (Z : NNReal → Ω → ℝ) (hZ : IsLevyProcess Z P)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n ∧ e n < 1)
    (he0 : Tendsto e atTop (nhds 0))
    (hU : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T + 1 →
        |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
          Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      Tendsto r atTop (nhdsWithin (0 : ℝ) (Ioi 0)) ∧
      ∀ᵐ w ∂P,
        Tendsto (fun n => b * (T : ℝ) +
          (∫ z in Ioc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂(N.N w)) +
          (∫ z in Ioc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | r n < |x| ∧ |x| < 1}, z.2 ∂(N.N w)) -
          (T : ℝ) * ∫ x in {x : ℝ | r n < |x| ∧ |x| < 1}, x ∂ν)
          atTop (nhds (Z T w)) := by
  sorry
end Kyprianou.Ch04
