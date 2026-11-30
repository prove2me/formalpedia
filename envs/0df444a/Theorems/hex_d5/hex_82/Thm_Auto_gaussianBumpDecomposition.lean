-- Prove2me | Theorems.hex_d5.hex_82.Thm_Auto_gaussianBumpDecomposition
-- name    : Auto.gaussianBumpDecomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:12.091782+00:00
-- url     : https://prove2.me/theorems/d582cbb0-3259-4c45-bc6d-cbcc3580ccc8
-- title:
--   Auto: gaussian Bump Decomposition
-- statement:
--   **Lemma.**
--
--   Let $\phi$ be a $W_0(\mathbb{R})$ function such that
--   $\widehat{\phi}$ is supported in $[-1,1]$ and equal to $1$ on $[-1/2,1/2]$.
--   Let $\mu_\pm,\lambda_\pm\in\mathbb R$ be positive and satisfy
--
--   $$
--   2\mu_-\le 2\lambda_-\le \lambda_+\le \mu_+,
--   $$
--
--   and let $\nu\in [-1,0)$.
--
--   Define a function $\rho$ by
--
--   $$
--   \rho = \mathcal F^{-1}\left(\xi \mapsto (\widehat{\phi}(\lambda_-\xi) -
--   \widehat{\phi}(\lambda_+\xi)) (\mathfrak{g}(\mu_- \xi)-\mathfrak{g}(\mu_+\xi))^{\nu}\right).
--   $$
--
--   Also, for $\xi \in \mathbb{R}$ we define
--
--   $$
--       \varrho_0(\xi)=(\mathfrak{g}(\mu_{-}|\nu|^{1/2}\xi))^{-1}\widehat{\phi}(\lambda_{-}\xi)
--   $$
--
--   $$
--       \varrho_1(\xi)=-(\mathfrak{g}(\mu_{-}|\nu|^{1/2}\xi))^{-1}\widehat{\phi}(\lambda_{+}\xi)
--   $$
--
--   $$
--   \varrho_2(\xi)=(\mathfrak{g}(\mu_{-}|\nu|^{1/2}\xi))^{-1}
--   \left(\widehat{\phi}(\lambda_{-}\xi)-\widehat{\phi}(\lambda_{+}\xi) \right)
--   \left((1-\mathfrak{g}(t\xi))^{\nu}
--       -1\right)
--   $$
--
--   with $t=\sqrt{\mu_{+}^2-\mu_{-}^2}$.
--   Then $\rho$ is a well-defined continuous function and
--
--   $$
--   \rho=\sum_{l\in [3)} \mathcal F^{-1} (\varrho_l).
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14747-L14827
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14747-L14827

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.gaussianBumpDecomposition (phi phiHat : ℝ → ℂ) (hphi : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus) (_hmuPlus : 0 < muPlus)
    (_hlambdaMinus : 0 < lambdaMinus) (_hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    Continuous (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu =
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu +
          fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu +
            fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu := by sorry
