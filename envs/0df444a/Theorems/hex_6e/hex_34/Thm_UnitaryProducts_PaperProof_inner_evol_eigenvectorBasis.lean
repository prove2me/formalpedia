-- Prove2me | Theorems.hex_6e.hex_34.Thm_UnitaryProducts_PaperProof_inner_evol_eigenvectorBasis
-- name    : UnitaryProducts.PaperProof.inner_evol_eigenvectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:57.822012+00:00
-- url     : https://prove2.me/theorems/6e348741-1937-5783-b2ec-d8b47ffe7bf1
-- title:
--   Paper Proof: inner evol eigenvector Basis
-- statement:
--   Exponentiation acts on every coordinate of a Hermitian eigenbasis by the
--   corresponding scalar phase, including repeated eigenvalues.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean#L24-L48
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean#L24-L48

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

theorem UnitaryProducts.PaperProof.inner_evol_eigenvectorBasis {A : 𝕄} (hA : A.IsHermitian)
    (j : Fin d) (v : 𝔼) :
    ⟪hA.eigenvectorBasis j, 𝒯 (evol A 1) v⟫_ℂ =
      Complex.exp (-I * (hA.eigenvalues j : ℂ)) * ⟪hA.eigenvectorBasis j, v⟫_ℂ := by sorry
