-- Prove2me | Theorems.hex_99.hex_23.Thm_UnitaryProducts_PaperProof_starProjection_eigenspaces_eq_proj
-- name    : UnitaryProducts.PaperProof.starProjection_eigenspaces_eq_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:13.921432+00:00
-- url     : https://prove2.me/theorems/992366da-a8f7-589f-958e-6ae919f4c868
-- title:
--   Paper Proof: star Projection eigenspaces eq proj
-- statement:
--   For an operator diagonal in an orthonormal basis, the orthogonal projector
--   onto selected eigenspaces keeps exactly the coordinates with selected eigenvalue.
--   No injectivity of the scalar function is required.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean#L53-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean#L53-L108

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.starProjection_eigenspaces_eq_proj
    (b : OrthonormalBasis (Fin d) ℂ 𝔼) (ev : Fin d → ℝ) (f : ℝ → ℂ)
    (T : 𝔼 →L[ℂ] 𝔼) (S : Set ℂ)
    (hdiag : ∀ j v, ⟪b j, T v⟫_ℂ = f (ev j) * ⟪b j, v⟫_ℂ) :
    (⨆ z ∈ S, Module.End.eigenspace T.toLinearMap z).starProjection =
      proj b ev {x | f x ∈ S} := by sorry
