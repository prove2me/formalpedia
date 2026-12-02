-- Prove2me | Theorems.hex_d9.hex_a5.Thm_UnitaryProducts_evol_eq_exp
-- name    : UnitaryProducts.evol_eq_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:32.377472+00:00
-- url     : https://prove2.me/theorems/d9a5de67-ca98-5e2e-b1cc-f3c69e8f6e22
-- title:
--   Unitary Products: evol eq exp
-- statement:
--   The Unitary Products construction uses the evol eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L156-L158
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L156-L158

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

theorem UnitaryProducts.evol_eq_exp (H : 𝕄) (τ : ℝ) : evol H τ = exp (-((τ : ℂ) • (I • H))) := by sorry
