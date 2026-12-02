-- Prove2me | Theorems.hex_9e.hex_b3.Thm_UnitaryProducts_Prose_local_first_three_terms_eq_zero
-- name    : UnitaryProducts.Prose.local_first_three_terms_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:38.382148+00:00
-- url     : https://prove2.me/theorems/9eb32102-5438-59d6-8d7a-253d6c92d8e8
-- title:
--   Prose: local first three terms eq zero
-- statement:
--   Equation (4.1) makes the first three terms of the residual cancel.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L54-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L54-L57

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.local_first_three_terms_eq_zero (K₀ D Y Yd : 𝕄) (τ : ℝ)
    (heq : Yd + I • (K₀ * Y - Y * K₀) = τ • D) :
    τ • D - Yd - I • (K₀ * Y - Y * K₀) = 0 := by sorry
