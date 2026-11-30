-- Prove2me | Theorems.hex_b9.hex_de.Thm_LinearMap_IsSymmetric_davisKahan_spectralProjection_closedInterval_hdp
-- name    : LinearMap.IsSymmetric.davisKahan_spectralProjection_closedInterval_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:52:50.332355+00:00
-- url     : https://prove2.me/theorems/b9defdc0-a6fd-5dd0-a078-03c296302cc0
-- title:
--   Is Symmetric: davis Kahan spectral Projection closed Interval hdp
-- statement:
--   HDP Lemma 4.1.16, Davis-Kahan inequality for spectral projections, in the closed-interval
--   normalization used in the proof.  The interval `I` is `[c - r, c + r]`, and `J` is any set
--   `δ`-separated from it.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L656-L706
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L656-L706

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.davisKahan_spectralProjection_closedInterval_hdp {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {J : Set ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hsep : Set.SeparatedBy δ (Set.Icc (c - r) (c + r)) J) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn (Set.Icc (c - r) (c + r))).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by sorry
