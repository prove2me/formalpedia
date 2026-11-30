-- Prove2me | Theorems.hex_82.hex_8b.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1
-- name    : Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:37:13.374801+00:00
-- url     : https://prove2.me/theorems/828bc821-b60c-4af0-8b25-2b344be40e0d
-- title:
--   Canonical pure-jump model retaining its source-faithful uniform cutoff approximation
-- statement:
--   Construct a pure-jump Levy process from the same KLS Poisson random measure as Chapter 4. Keep a deterministic closed-annulus cutoff sequence converging locally uniformly to that process, rather than discarding it when proving the Levy-Ito decomposition.
-- source:
--   Kyprianou Chapter 2 source-faithful Levy-Ito construction and Exercise 4.5

import Mathlib
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson Kyprianou
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Source-faithful canonical pure-jump process with its actual uniform cutoff sequence retained. -/
theorem Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1 (b : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ) (e : ℕ → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,0,ν,hν⟩ ξ)) ∧
          (∀ n, 0 < e n ∧ e n < 1) ∧ Tendsto e atTop (nhds 0) ∧
          (∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
            ∀ s : NNReal, s ≤ T + 1 →
              |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
                Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) := by
  sorry
