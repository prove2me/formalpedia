-- Prove2me | Theorems.hex_ac.hex_44.Thm_UnitaryProducts_norm_exp_sub_exp_le
-- name    : UnitaryProducts.norm_exp_sub_exp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:42.502803+00:00
-- url     : https://prove2.me/theorems/ac446a71-f30e-5d0f-888e-c846b4fbe340
-- title:
--   Unitary Products: norm exp sub exp le
-- statement:
--   **Lipschitz bound for the exponential**: `‖e^{A} - e^{B}‖ ≤ ‖A - B‖ e^{max(‖A‖, ‖B‖)}`.
--   Differentiate `v ↦ e^{vA} e^{(1-v)B}`, whose derivative is `e^{vA} (A - B) e^{(1-v)B}`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Exponential.lean#L43-L71
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Exponential.lean#L43-L71

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_exp_sub_exp_le (A B : 𝕄) :
    ‖exp A - exp B‖ ≤ ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) := by sorry
