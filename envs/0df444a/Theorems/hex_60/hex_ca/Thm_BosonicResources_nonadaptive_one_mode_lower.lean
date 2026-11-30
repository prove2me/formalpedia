-- Prove2me | Theorems.hex_60.hex_ca.Thm_BosonicResources_nonadaptive_one_mode_lower
-- name    : BosonicResources.nonadaptive_one_mode_lower
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T18:45:07.905903+00:00
-- url     : https://prove2.me/theorems/60ca1e26-bdf5-4fed-8811-a98990c3c6c5
-- title:
--   One-mode lower bound for nonadaptive Gaussian tomography
-- statement:
--   Every nonadaptive one-mode Gaussian learner, including learners with shared randomness and randomized output, needs at least a constant times E/epsilon squared copies to learn all centered Gaussian states with covariance bounded by E, at success probability two thirds.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, arXiv:2603.18136, Theorem 7 and Appendix E, Theorem S12.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_8d.hex_75.Def_BosonicResources_NonadaptiveGaussianScheme
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace BosonicResources

/-- One-mode lower bound for nonadaptive Gaussian tomography. -/
theorem nonadaptive_one_mode_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∀ E : ℝ, E₀ ≤ E → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (Λ : Type) [MeasurableSpace Λ] (Sch : NonadaptiveGaussianScheme 1 N Λ)
        (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
        IsMarkovKernel est →
        (∀ (ρ : State (Occupation (Fin 1))) (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
          IsGaussianState ρ 0 S →
          (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
          ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε) →
        c * (E / ε ^ 2) ≤ N := by sorry

end BosonicResources
