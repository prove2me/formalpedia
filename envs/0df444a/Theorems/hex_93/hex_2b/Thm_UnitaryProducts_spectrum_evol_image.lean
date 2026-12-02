-- Prove2me | Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image
-- name    : UnitaryProducts.spectrum_evol_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:45.285167+00:00
-- url     : https://prove2.me/theorems/932bad88-33b8-5d0c-a285-9ce66ecbf6e5
-- title:
--   Unitary Products: spectrum evol image
-- statement:
--   Spectral mapping for the unit-time evolution: for Hermitian $A$, the spectrum of
--   $e^{-iA}$ is $\{e^{-i\theta} : \theta \in \operatorname{spec} A\}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L92-L105
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L92-L105

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.spectrum_evol_image {A : 𝕄} (hA : A.IsHermitian) :
    spectrum ℂ (evol A 1) = (fun θ : ℝ ↦ Complex.exp (-I*(θ:ℂ))) '' spectrum ℝ A := by sorry
