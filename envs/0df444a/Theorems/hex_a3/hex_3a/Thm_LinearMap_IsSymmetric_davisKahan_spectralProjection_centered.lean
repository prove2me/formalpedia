-- Prove2me | Theorems.hex_a3.hex_3a.Thm_LinearMap_IsSymmetric_davisKahan_spectralProjection_centered
-- name    : LinearMap.IsSymmetric.davisKahan_spectralProjection_centered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:03.396975+00:00
-- url     : https://prove2.me/theorems/a33ac438-73c3-5c75-8187-4b0afe7f90ea
-- title:
--   Is Symmetric: davis Kahan spectral Projection centered
-- statement:
--   HDP Lemma 4.1.16 in the centered form used in the proof.
--
--   If the selected eigenvalues of `A` lie within distance `r` of `c`, while the selected
--   eigenvalues of `B` are at least distance `r + δ` from `c`, then the product of the corresponding
--   spectral projections satisfies `‖QP‖ ≤ ‖A - B‖ / δ`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L548-L649
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L548-L649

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

theorem LinearMap.IsSymmetric.davisKahan_spectralProjection_centered {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {I J : Set ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r)
    (hJ : ∀ j : Fin n, hB.eigenvalues hn j ∈ J →
      r + δ ≤ |hB.eigenvalues hn j - c|) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by sorry
