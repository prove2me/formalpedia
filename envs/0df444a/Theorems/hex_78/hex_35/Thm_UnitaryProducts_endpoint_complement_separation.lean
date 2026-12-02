-- Prove2me | Theorems.hex_78.hex_35.Thm_UnitaryProducts_endpoint_complement_separation
-- name    : UnitaryProducts.endpoint_complement_separation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:30.448778+00:00
-- url     : https://prove2.me/theorems/78358006-1307-5a2b-95cd-189cacbce37b
-- title:
--   Unitary Products: endpoint complement separation
-- statement:
--   Weyl gives the relative separation from the original interval to the continued complement.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean#L44-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean#L44-L50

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

theorem UnitaryProducts.endpoint_complement_separation {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {m r γ : ℝ}
    (hg : HasGap hA m r γ) (hsmall : ‖A - D‖ < γ / 2)
    (i : Fin d) (hi : i ∈ endpointComplement hD m r γ) :
    r + (γ - ‖A-D‖) ≤ |hD.eigenvalues i-m| := by sorry
