-- Prove2me | Theorems.hex_49.hex_29.Thm_UnitaryProducts_norm_I_smul_adL_le
-- name    : UnitaryProducts.norm_I_smul_adL_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:31.497079+00:00
-- url     : https://prove2.me/theorems/4929ed75-30b3-53b2-80c7-5badee159187
-- title:
--   Unitary Products: norm I smul ad L le
-- statement:
--   `‖i·ad_H‖ ≤ 2 ‖H - c‖`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L82-L85
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L82-L85

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_I_smul_adL_le (H : 𝕄) (c : ℂ) : ‖I • adL H‖ ≤ 2 * ‖H - c • 1‖ := by sorry
