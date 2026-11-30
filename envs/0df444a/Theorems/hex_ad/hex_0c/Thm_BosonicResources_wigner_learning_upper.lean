-- Prove2me | Theorems.hex_ad.hex_0c.Thm_BosonicResources_wigner_learning_upper
-- name    : BosonicResources.wigner_learning_upper
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T18:17:50.018109+00:00
-- url     : https://prove2.me/theorems/ad0c6fca-ef4a-5209-8d8f-1eb9ba8d4fbc
-- title:
--   Adaptive Gaussian learning of the Wigner law
-- statement:
--   The upper-bound clause of BosonicResources.theorem_1: on bounded-covariance n-mode Gaussian states, a Gaussian adaptive scheme estimates their Wigner distributions to total variation error epsilon with probability at least two thirds and at the sample bound in Theorem S1.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, arXiv:2603.18136, Theorem 1 and Appendix B, Theorem S1.

import Mathlib
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_94.hex_56.Def_BosonicLearn_transcriptLaw
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open MarkovChainCLT (tvDist)
open scoped ENNReal Matrix

namespace BosonicResources

/-- The adaptive Gaussian upper bound in Theorem 1, stated independently of its
collective lower bound. -/
theorem wigner_learning_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℝ, 16 ≤ E →
      ∃ N : ℕ, (N : ℝ) ≤ C * ((n : ℝ) ^ 2 / ε ^ 2 +
          ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
        ∃ Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
          ∃ est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n))
              (ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))),
            IsMarkovKernel est ∧
            ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
                (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
              IsGaussianState ρ μ S →
              (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
              ENNReal.ofReal (2 / 3) ≤
                ∫⁻ x, est x {ν | tvDist (ν : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
                  (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ ε} ∂(transcriptLaw Sch ρ.coefficients) := by sorry

end BosonicResources
