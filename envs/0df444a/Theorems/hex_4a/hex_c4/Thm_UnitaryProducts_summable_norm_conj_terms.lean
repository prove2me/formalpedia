-- Prove2me | Theorems.hex_4a.hex_c4.Thm_UnitaryProducts_summable_norm_conj_terms
-- name    : UnitaryProducts.summable_norm_conj_terms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:51.064979+00:00
-- url     : https://prove2.me/theorems/4ac47baf-2db8-5161-b493-4c2010d75cd3
-- title:
--   Unitary Products: summable norm conj terms
-- statement:
--   The terms of the conjugation series are absolutely summable.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L170-L179
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L170-L179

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

theorem UnitaryProducts.summable_norm_conj_terms [NeZero d] (H E : 𝕄) (τ : ℝ) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E)‖) := by sorry
