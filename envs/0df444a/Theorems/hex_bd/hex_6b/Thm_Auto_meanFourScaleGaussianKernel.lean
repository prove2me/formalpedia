-- Prove2me | Theorems.hex_bd.hex_6b.Thm_Auto_meanFourScaleGaussianKernel
-- name    : Auto.meanFourScaleGaussianKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:57.742614+00:00
-- url     : https://prove2.me/theorems/bd6b35c0-3723-4367-af2a-a84d7df90c8b
-- title:
--   Auto: mean Four Scale Gaussian Kernel
-- statement:
--   **Proposition (mean value four scale Gaussian kernel estimate).**
--
--   Let $c>0$, $N\in \mathbb N$ with $N\geq 2$ and assume that $\phi$ is a $W_0(\mathbb{R})$ function
--   such that
--   $\widehat{\phi}$ is supported in $[-1,1]$ and equal to $1$ on $[-1/2,1/2]$ and $\widehat{\phi}$ is
--   $N$ times continuously differentiable and $\max_{0\leq m \leq N} \|\widehat{\phi}^{(m)}\|_{\infty}
--   \leq c$.
--   Let $\mu_\pm,\lambda_\pm\in\mathbb R$ be positive and satisfy (`E:assumption-on-mu-lambda`). Assume,
--   in addition, that $\lambda_{+}=2\lambda_{-}$.
--   Let $\nu\in [-1,0)$ and let $\rho$ be defined by (`E:definition-rho`).
--   Then for all $x,y \in\mathbb{R}$,
--
--   $$
--   |\rho(x+y)-\rho(x)| \le c C_{\text{mean value four scale Gaussian kernel estimate},N} \min(1,2\pi
--   \lambda_{+}^{-1}|y|) (\langle x+y\rangle^N_{(\lambda_+)}+
--   \langle x\rangle^N_{(\lambda_+)}),
--   $$
--
--   where
--
--   $$
--   C_{\text{mean value four scale Gaussian kernel estimate},N} = C_{\text{mean value bump
--   estimate},N}\left(5\max_{0\leq l \leq N} C_{\text{L:gaussian-bump-estimate},l} +4\max_{0\leq l \leq
--   N} 2^lC_{\text{L:second-gaussian-estimate},l}\right).
--   $$
--
--   See also `Auto.meanFourScaleGaussianKernel`,
--   `Auto.meanValueBumpEstimate`,
--   `Auto.gaussianBumpEstimate`,
--   `Auto.secondGaussianEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16163-L16366
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16163-L16366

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

theorem Auto.meanFourScaleGaussianKernel (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phi phiHat : ℝ → ℂ) (hphiW0 : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) (hc : 0 < c)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ)
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus)
    (hlambdaEq : lambdaPlus = 2 * lambdaMinus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      ∀ x y : ℝ,
        ‖fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu (x + y) -
          fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
          c * C_meanFourScaleGaussianKernel N *
            min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
              (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by sorry
