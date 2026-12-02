-- Prove2me | Theorems.hex_76.hex_ec.Thm_UnitaryProducts_endpoint_projector_bound
-- name    : UnitaryProducts.endpoint_projector_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:19:37.295157+00:00
-- url     : https://prove2.me/theorems/76ec20d7-4d82-53e6-a0b0-eaf9a1f34957
-- title:
--   Unitary Products: endpoint projector bound
-- statement:
--   Actual separation, relative Weyl comparison, and the factor-one projector estimate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean#L66-L98
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean#L66-L98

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

theorem UnitaryProducts.endpoint_projector_bound {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {m r γ : ℝ}
    (hr : 0 ≤ r) (hg : HasGap hA m r γ)
    (hsmall : ‖A - D‖ < γ / 2) (hne : (endpointComplement hD m r γ).Nonempty) :
    let δ := endpointSeparation hD m r γ hne
    (1-‖A-D‖/γ)*γ ≤ δ ∧ γ/2 < δ ∧
      ‖windowProj m r A-windowProj m (r+γ/2) D‖ ≤ ‖A-D‖/δ := by sorry
