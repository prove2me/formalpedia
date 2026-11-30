-- Prove2me | Theorems.hex_8a.hex_f8.Thm_BosonicResources_nonadaptive_one_mode_upper
-- name    : BosonicResources.nonadaptive_one_mode_upper
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T18:45:01.582973+00:00
-- url     : https://prove2.me/theorems/8af83e1d-0f62-47bd-827e-a108e8f8c406
-- title:
--   One-mode upper bound for nonadaptive Gaussian tomography
-- statement:
--   A nonadaptive one-mode Gaussian measurement scheme and a randomized estimator learn all Gaussian states with covariance bounded by E in trace distance epsilon with a constant times E log(E)/epsilon squared copies at success probability two thirds.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, arXiv:2603.18136, Theorem 7 and Appendix E, Theorem S13.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_8d.hex_75.Def_BosonicResources_NonadaptiveGaussianScheme
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace BosonicResources

/-- One-mode upper bound for nonadaptive Gaussian tomography. -/
theorem nonadaptive_one_mode_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 2 ≤ E → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, (N : ℝ) ≤ C * (E * Real.log E / ε ^ 2) ∧
        ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Sch : NonadaptiveGaussianScheme 1 N Λ)
          (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
          IsMarkovKernel est ∧
          ∀ (ρ : State (Occupation (Fin 1))) (μ : Fin 1 ⊕ Fin 1 → ℝ)
              (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
            IsGaussianState ρ μ S →
            (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε := by sorry

end BosonicResources
