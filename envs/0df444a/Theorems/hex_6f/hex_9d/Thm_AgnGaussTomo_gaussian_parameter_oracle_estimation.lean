-- Prove2me | Theorems.hex_6f.hex_9d.Thm_AgnGaussTomo_gaussian_parameter_oracle_estimation
-- name    : AgnGaussTomo.gaussian_parameter_oracle_estimation
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:34:40.035558+00:00
-- url     : https://prove2.me/theorems/6f9d6c76-6968-57a3-bae3-6950c29a92d6
-- title:
--   A Gaussian estimator with a simultaneous total variation oracle inequality
-- statement:
--   Fix a dimension $d\ge1$, a confidence level $0<\delta<1$, and a sampling accuracy $0<\eta\le1$. There are measurable estimates $\widehat\mu$ and $\widehat\Sigma$, with positive definite covariance on every sample, based on at most
--   $$
--   32768\,d^2\eta^{-2}\log(e+d+\delta^{-1}+\eta^{-1})
--   $$
--   independent observations. For every sampling distribution $P$ on $\mathbb R^d$, one event of probability at least $1-\delta$ satisfies, simultaneously for every nondegenerate Gaussian $G$,
--   $$
--   d_{\mathrm{TV}}\!\left(\mathcal N(\widehat\mu,\widehat\Sigma),G\right)
--   \le 2\,d_{\mathrm{TV}}(P,G)+7\eta .
--   $$
--   The estimator depends on $d,\delta,\eta$. The same estimator thus applies when the distance from $P$ to its best Gaussian approximation is unknown.
-- source:
--   Auxiliary Gaussian estimation result for Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Section 2.3 and Theorem 3.6. The uniform deviation proof is adapted from StatLean/Stat-Lean, revision b972a0814e305fc132179660e3b2f9f1bfaf5b92. The countable minimum-discrepancy selection gives the oracle inequality stated here.

import Mathlib
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped ENNReal

theorem AgnGaussTomo.gaussian_parameter_oracle_estimation (d : ℕ) (hd : 1 ≤ d) (δ η : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ)
      (meanEst : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
      (covEst : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ),
      (N : ℝ) ≤ 32768 * (d : ℝ)^2 * Real.log (Real.exp 1 + d + 1/δ + 1/η) / η^2 ∧
      Measurable meanEst ∧ (∀ i j, Measurable (fun x => covEst x i j)) ∧
      (∀ x, (covEst x).PosDef) ∧
      ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧
          ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (P : Measure _)) G ∧
          ∀ x ∈ G, ∀ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
            S.PosDef →
            tvDist (multivariateGaussian (meanEst x) (covEst x)) (multivariateGaussian μ S) ≤
              2 * tvDist (P : Measure _) (multivariateGaussian μ S) + 7 * η := by sorry
