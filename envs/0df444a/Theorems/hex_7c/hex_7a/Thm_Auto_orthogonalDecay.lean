-- Prove2me | Theorems.hex_7c.hex_7a.Thm_Auto_orthogonalDecay
-- name    : Auto.orthogonalDecay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:21:55.745703+00:00
-- url     : https://prove2.me/theorems/7c7a7ad5-89cd-45a7-bab5-1f371df2c1e0
-- title:
--   Auto: orthogonal Decay
-- statement:
--   **Proposition (orthogonal decay).**
--
--   Let $\alpha_0,\alpha_1\in\mathbb{R}^2$ be linearly independent unit vectors.
--   Let $\alpha_{m}^\perp$ be unit vectors orthogonal to $\alpha_m$ and note that $\alpha_0\cdot
--   \alpha_1^\perp\neq 0$. Setting
--   $$
--   C_{\text{orthogonal decay}, \alpha_0,\alpha_1,n_0,n_1}=\max( (2 |\alpha_0\cdot
--       \alpha_1^\perp|^{-1})^{n_0},(2 |\alpha_0\cdot \alpha_1^\perp|^{-1})^{n_1}) \, ,
--   $$
--
--   then for all $n_0,n_1,s_0,s_1>0$ and $x\in\mathbb{R}^2$,
--
--   $$
--       \langle x\cdot \alpha_0\rangle_{(s_0)}^{n_0} \langle x\cdot \alpha_1\rangle_{(s_1)}^{n_1}
--   \le C_{\text{orthogonal decay},\alpha_0,\alpha_1,n_0,n_1} (\langle x\cdot
--   \alpha_0\rangle_{(s_0)}^{n_0} \langle x\cdot \alpha_0^\perp\rangle_{(s_1)}^{n_1} +
--   \langle x\cdot \alpha_1^\perp\rangle_{(s_0)}^{n_0} \langle x\cdot \alpha_1\rangle_{(s_1)}^{n_1}).
--   $$
--
--   See also `Auto.orthogonalDecay`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7405-L7452
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7405-L7452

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

theorem Auto.orthogonalDecay
    (α₀ α₁ x : EuclideanSpace ℝ (Fin 2))
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1)
    (hlin : LinearIndependent ℝ ![α₀, α₁])
    (n₀ n₁ s₀ s₁ : ℝ) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
        scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁) ≤
      C_orthogonalDecay α₀ α₁ n₀ n₁ *
        (scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
            scaledBracketBumpReal n₁ s₁
              (inner ℝ x
                ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₀)) +
          scaledBracketBumpReal n₀ s₀
              (inner ℝ x
                ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)) *
            scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁)) := by sorry
