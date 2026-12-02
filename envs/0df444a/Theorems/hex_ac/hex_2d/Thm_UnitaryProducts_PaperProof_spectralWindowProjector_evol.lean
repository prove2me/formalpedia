-- Prove2me | Theorems.hex_ac.hex_2d.Thm_UnitaryProducts_PaperProof_spectralWindowProjector_evol
-- name    : UnitaryProducts.PaperProof.spectralWindowProjector_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:40:18.455938+00:00
-- url     : https://prove2.me/theorems/ac2d4b39-3a99-54e2-bf7a-ec5d5d5e9d52
-- title:
--   Paper Proof: spectral Window Projector evol
-- statement:
--   The endpoint projector of Definition 2.5 for a unitary exponential is the
--   Hermitian spectral projector selecting exactly its phases in the stated arc.
--   This equality retains phase coincidences and needs no choice of logarithm branch.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean#L113-L123
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean#L113-L123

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

theorem UnitaryProducts.PaperProof.spectralWindowProjector_evol {A : 𝕄} (hA : A.IsHermitian) (α β : ℝ) :
    Paper.spectralWindowProjector true (evol A 1) α β =
      specProj hA {x : ℝ | ∃ θ ∈ Ioo α β,
        Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))} := by sorry
