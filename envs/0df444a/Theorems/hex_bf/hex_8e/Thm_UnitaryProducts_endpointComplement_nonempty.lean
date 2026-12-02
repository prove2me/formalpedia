-- Prove2me | Theorems.hex_bf.hex_8e.Thm_UnitaryProducts_endpointComplement_nonempty
-- name    : UnitaryProducts.endpointComplement_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:19:24.398706+00:00
-- url     : https://prove2.me/theorems/bf8e12fb-e4da-5ed5-8e31-86fdc8882a38
-- title:
--   Unitary Products: endpoint Complement nonempty
-- statement:
--   A proper continuous band has a nonempty continued complement under the half-gap condition.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean#L53-L63
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean#L53-L63

module
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.endpointComplement_nonempty {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {m r γ : ℝ}
    (hg : HasGap hA m r γ) (hsmall : ‖A - D‖ < γ / 2)
    (hproper : ∃ i, r < |hA.eigenvalues i - m|) :
    (endpointComplement hD m r γ).Nonempty := by sorry
