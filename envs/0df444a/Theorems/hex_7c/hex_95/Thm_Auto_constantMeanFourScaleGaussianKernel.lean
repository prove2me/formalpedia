-- Prove2me | Theorems.hex_7c.hex_95.Thm_Auto_constantMeanFourScaleGaussianKernel
-- name    : Auto.constantMeanFourScaleGaussianKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:28:21.587103+00:00
-- url     : https://prove2.me/theorems/7c9524b9-a6a5-5790-9782-09d4ccf35850
-- title:
--   Auto: constant Mean Four Scale Gaussian Kernel
-- statement:
--   **Lemma (constant $C_{\text{mean value four scale Gaussian kernel estimate},N}$).**
--
--   For every $N\in\mathbb{N}$,
--
--   $$
--   C_{\text{mean value four scale Gaussian kernel estimate},N}\le2^{30(N+1)^3}.
--   $$
--
--   Moreover,
--
--   $$
--   C_{\text{mean value four scale Gaussian kernel estimate},2}<2^{45}.
--   $$
--
--   See also `Auto.meanFourScaleGaussianKernel`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16556-L16559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16556-L16559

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

theorem Auto.constantMeanFourScaleGaussianKernel :
    (∀ N : ℕ, C_meanFourScaleGaussianKernel N ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3)) ∧
      C_meanFourScaleGaussianKernel 2 < (2 : ℝ) ^ 45 := by sorry
