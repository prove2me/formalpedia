-- Prove2me | Theorems.hex_d5.hex_5d.Thm_AgnGaussTomo_calibrated_gaussian_reconstruction
-- name    : AgnGaussTomo.calibrated_gaussian_reconstruction
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:59:42.403853+00:00
-- url     : https://prove2.me/theorems/d55dfa2a-d6eb-5986-8e32-941821346975
-- title:
--   Energy-independent robust reconstruction with a calibrated Gaussian seed
-- statement:
--   For n >= 1, tolerance 0 < t <= 1/20000 and failure probability delta, there is one Gaussian-valued decoder that accepts the known probe covariance and fresh general-dyne outcomes. When the probe covariance W is bounded by twice S, and the state is within trace distance t of an n-mode Gaussian with covariance S, the decoder succeeds up to 60000 n t in trace distance. It uses O(n^2 log(e+n+1/delta+1/t)/t^2) copies. A measurable event certifies success for every state and every compatible readout.
-- source:
--   Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Theorem 3.4 and Appendix A.2.2. This separates the measurable calibration and reconstruction steps and accounts explicitly for per-round confidence.

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open MeasureTheory BosonicLearn BosonicResources Matrix
open scoped ENNReal Matrix

namespace AgnGaussTomo

theorem calibrated_gaussian_reconstruction (n : ℕ) (hn : 1≤n)
    (δ t : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (ht : 0<t) (ht1 : t≤1/20000) :
    ∃ (B : ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/t)/t^2 ∧
      (∀ W x, est W x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal t →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W x).coefficients ≤ ENNReal.ofReal (60000*(n:ℝ)*t) := by sorry

end AgnGaussTomo
