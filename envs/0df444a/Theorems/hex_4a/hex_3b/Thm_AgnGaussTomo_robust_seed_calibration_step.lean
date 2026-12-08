-- Prove2me | Theorems.hex_4a.hex_3b.Thm_AgnGaussTomo_robust_seed_calibration_step
-- name    : AgnGaussTomo.robust_seed_calibration_step
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:48:13.683069+00:00
-- url     : https://prove2.me/theorems/4a3badf4-0c8e-5f38-addc-65fe3f0c534e
-- title:
--   One robust unsqueezing round with a measurable countable family of pure Gaussian seeds
-- statement:
--   Fix n >= 1 and 0 < delta < 1. There is a countable table of pure Gaussian seeds starting at the vacuum and a jointly measurable index from the current seed covariance and fresh measurement outcomes. For any n-mode state within trace distance 1/20000 of a Gaussian reference with covariance S, if the current seed covariance W is bounded by rS for r >= 2, the selected covariance is bounded by sqrt(r) S with probability at least 1-delta. The batch size is O(n^2 log(n+1/delta)). The same index and seed table work for every reference, measured state and admissible Gaussian readout.
-- source:
--   Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Theorem 3.4 and Appendix A.2.2. The proof represents unsqueezing by repeated general-dyne measurements and uses the countable covariance grid and the Riccati identity from the public adaptive seed calibration for arXiv:2603.18136.

import Mathlib
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open MeasureTheory BosonicLearn BosonicResources Matrix
open scoped Matrix ENNReal

namespace AgnGaussTomo

theorem robust_seed_calibration_step (n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (seed : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (next : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ×
        (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → ℕ),
      (N:ℝ) ≤ 32768 * ((n+n:ℕ):ℝ)^2 * Real.log (Real.exp 1+(n+n:ℕ)+1/δ+20000) * 20000^2 ∧
      Measurable (fun v : ((Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) ×
        (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n))) => next (v.1,v.2)) ∧ seed 0 = (1/2:ℝ) • 1 ∧
      (∀ k, ∃ τ : State (Occupation (Fin n)), IsGaussianState τ 0 (seed k) ∧ IsPure τ) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (r : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal (1/20000) →
        2 ≤ r → (r • S-W).PosSemidef →
        ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin N => P.law ρ.coefficients)
          {x | (Real.sqrt r • S - seed (next (W,x))).PosSemidef} := by sorry

end AgnGaussTomo
