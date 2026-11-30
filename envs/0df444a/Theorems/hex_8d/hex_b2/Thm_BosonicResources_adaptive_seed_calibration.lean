-- Prove2me | Theorems.hex_8d.hex_b2.Thm_BosonicResources_adaptive_seed_calibration
-- name    : BosonicResources.adaptive_seed_calibration
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T18:17:36.084941+00:00
-- url     : https://prove2.me/theorems/8db234a1-e776-5390-8544-a8c863ef94a4
-- title:
--   Adaptive calibration of a Gaussian measurement seed
-- statement:
--   For an unknown n-mode Gaussian state of covariance S bounded by E times the identity, a Gaussian prefix with the iterated-logarithmic calibration budget selects a measurable seed matrix V for its last POVM, with V at most 2S in Loewner order with probability at least 5/6. This is the physical seed of the final readout supplied by adaptive unsqueezing.
-- source:
--   Chen et al., arXiv:2603.18136, Appendix B.4, learn-to-unsqueeze stage; Bittel et al., arXiv:2508.14979, adaptive unsqueezing algorithm.

import Mathlib
import Definitions.hex_94.hex_56.Def_BosonicLearn_transcriptLaw
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace BosonicResources

/-- The learn-to-unsqueeze stage of Appendix B, Lemma B.4, expressed through the
physical seed of the readout measurement. A calibration prefix of length L selects
a general-dyne measurement with seed covariance V. With probability at least 5/6,
V is at most twice the unknown covariance in Loewner order. Indeed, if the
unsqueezed covariance is at least I/4, then the pulled-back heterodyne seed is
at most twice the original covariance. The final round records this physical
measurement so that it can subsequently be repeated on fresh copies. -/
theorem adaptive_seed_calibration :
  ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ E : ℝ, 16 ≤ E →
    ∃ L : ℕ, (L:ℝ) ≤ A * (((n:ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
    ∃ Sch : AdaptiveScheme n (L+1) (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
    ∃ V : (Fin L → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    (∀ i j, Measurable (fun h => V h i j)) ∧
    (∀ h, IsGaussianMeasurement (Sch.povm (Fin.last L) h) (V h)) ∧
    ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
      (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      IsGaussianState ρ μ S → (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
      ENNReal.ofReal (5/6) ≤ (sequentialLaw (Sch.round ρ.coefficients) L (Nat.le_succ L))
        {h | ((2:ℝ) • S - V h).PosSemidef} := by sorry

end BosonicResources
