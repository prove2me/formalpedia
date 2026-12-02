-- Prove2me | Theorems.hex_9e.hex_a2.Thm_UnitaryProducts_hasSum_exp_smul
-- name    : UnitaryProducts.hasSum_exp_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:34.60993+00:00
-- url     : https://prove2.me/theorems/9ea2d7f9-7ca9-576d-9b66-e9cf6f5419d7
-- title:
--   Unitary Products: has Sum exp smul
-- statement:
--   The Unitary Products construction uses the has Sum exp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L160-L163
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L160-L163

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

theorem UnitaryProducts.hasSum_exp_smul (X : 𝕄) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * z ^ n) • X ^ n) (exp (z • X)) := by sorry
