-- Prove2me | Theorems.hex_6f.hex_08.Thm_Auto_constantSecondGaussianEstimate
-- name    : Auto.constantSecondGaussianEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:28:35.865412+00:00
-- url     : https://prove2.me/theorems/6f08aad8-8519-57d4-99f1-7ad2f2c33fda
-- title:
--   Auto: constant Second Gaussian Estimate
-- statement:
--   **Lemma (constant $C_{\text{L:second-gaussian-estimate},N}$).**
--
--   For every $N\in\mathbb{N}$,
--
--   $$
--   C_{\text{L:second-gaussian-estimate},N}\le2^{20(N+1)^3}.
--   $$
--
--   Moreover,
--
--   $$
--   C_{\text{L:second-gaussian-estimate},0}<2^{16},
--   \qquad
--   C_{\text{L:second-gaussian-estimate},1}<2^{22},
--   $$
--
--   $$
--   C_{\text{L:second-gaussian-estimate},2}<2^{38},
--   \qquad
--   C_{\text{L:second-gaussian-estimate},3}<2^{60}.
--   $$
--
--   See also `Auto.secondGaussianEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14143-L14149
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14143-L14149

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

theorem Auto.constantSecondGaussianEstimate (N : ℕ) :
    C_secondGaussianEstimate N ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) ∧
      C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 ∧ C_secondGaussianEstimate 1 < (2 : ℝ) ^ 22 ∧
        C_secondGaussianEstimate 2 < (2 : ℝ) ^ 38 ∧ C_secondGaussianEstimate 3 < (2 : ℝ) ^ 60 := by sorry
