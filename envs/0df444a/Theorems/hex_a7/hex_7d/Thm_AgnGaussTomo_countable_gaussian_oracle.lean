-- Prove2me | Theorems.hex_a7.hex_7d.Thm_AgnGaussTomo_countable_gaussian_oracle
-- name    : AgnGaussTomo.countable_gaussian_oracle
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:51:54.049066+00:00
-- url     : https://prove2.me/theorems/a77df85c-2093-5fb9-b240-8183b16f0261
-- title:
--   Robust Gaussian estimator with an observable countable output index
-- statement:
--   For observations in $\mathbb R^d$, a finite sample selects a measurable integer index in a fixed countable list of positive definite Gaussians. With probability at least $1-\delta$, the selected law is within $2d_{\mathrm{TV}}(P,G)+7\eta$ of every nondegenerate Gaussian $G$ simultaneously, where $P$ is the observation law. The number of samples is at most $32768 d^2\eta^{-2}\log(e+d+1/\delta+1/\eta)$. Selecting the integer index explicitly permits adaptive measurements to branch measurably on the estimate.
-- source:
--   The countable comparison family and measurable selector in the verified gaussian_parameter_oracle_estimation proof, reused for the warm start of the Gaussian-refinement protocol. The VC bound uses StatLean/Stat-Lean (Apache-2.0), commit b972a0814e305fc132179660e3b2f9f1bfaf5b92.

import Mathlib
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped ENNReal

theorem AgnGaussTomo.countable_gaussian_oracle (d : ℕ) (hd : 1 ≤ d) (δ η : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ)
      (pick : (Fin N → EuclideanSpace ℝ (Fin d)) → ℕ)
      (meanEst : ℕ → EuclideanSpace ℝ (Fin d))
      (covEst : ℕ → Matrix (Fin d) (Fin d) ℝ),
      (N : ℝ) ≤ 32768 * (d : ℝ)^2 * Real.log (Real.exp 1 + d + 1/δ + 1/η) / η^2 ∧
      Measurable pick ∧
      (∀ x, (covEst x).PosDef) ∧
      ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧
          ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (P : Measure _)) G ∧
          ∀ x ∈ G, ∀ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
            S.PosDef →
            tvDist (multivariateGaussian (meanEst (pick x)) (covEst (pick x))) (multivariateGaussian μ S) ≤
              2 * tvDist (P : Measure _) (multivariateGaussian μ S) + 7 * η := by sorry
