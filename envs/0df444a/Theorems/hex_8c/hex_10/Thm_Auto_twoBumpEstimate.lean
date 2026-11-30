-- Prove2me | Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate
-- name    : Auto.twoBumpEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:03:16.707425+00:00
-- url     : https://prove2.me/theorems/8c102a7f-25cb-5359-84f5-51a7ead0cc45
-- title:
--   Auto: two Bump Estimate
-- statement:
--   **Proposition (two bump estimate).**
--
--   Consider real numbers $x_i$ and  $s_i>0$ and $n_i>1$ for $i=0,1$.  Assume $s_0\ge s_1$ and define
--
--   $$
--        C_{\text{two bump estimate},n_0,n_1}=2^{1+\min(n_0,n_1)} [1+(\min(n_0,n_1)-1)^{-1}]
--   $$
--
--     Then
--
--   $$
--   | \int_{\mathbb{R}} (\prod_{i=0}^1 \left\langle x_i-p\right\rangle^{n_i}_{(s_i)}) dp|
--   \le C_{\text{two
--      bump estimate},n_0,n_1}
--   \left\langle x_0-x_1\right\rangle^{\min(n_0,n_1)}_{(s_0)}\, .
--   $$
--
--   See also `Auto.twoBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6991-L7053
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6991-L7053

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

theorem Auto.twoBumpEstimate (x₀ x₁ s₀ s₁ n₀ n₁ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₀)
    (hn₀ : 1 < n₀) (hn₁ : 1 < n₁) :
    |∫ p : ℝ, scaledBracketBumpReal n₀ s₀ (x₀ - p) *
      scaledBracketBumpReal n₁ s₁ (x₁ - p)| ≤
      C_twoBumpEstimate n₀ n₁ *
        scaledBracketBumpReal (min n₀ n₁) s₀ (x₀ - x₁) := by sorry
