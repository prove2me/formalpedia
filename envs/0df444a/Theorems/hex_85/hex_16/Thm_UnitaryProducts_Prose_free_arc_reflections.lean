-- Prove2me | Theorems.hex_85.hex_16.Thm_UnitaryProducts_Prose_free_arc_reflections
-- name    : UnitaryProducts.Prose.free_arc_reflections
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:29.762912+00:00
-- url     : https://prove2.me/theorems/85169033-e695-5c20-a463-16030cbbd8df
-- title:
--   Prose: free arc reflections
-- statement:
--   The trigonometric reflections at width `2π - θ` in the proof of
--   the walk comparison.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L74-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L74-L81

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

theorem UnitaryProducts.Prose.free_arc_reflections (θ : ℝ) :
    Real.sin ((2 * π - θ) / 2) = Real.sin (θ / 2) ∧
      Real.cos ((2 * π - θ) / 4) = Real.sin (θ / 4) ∧
      Real.cos ((2 * π - θ) / 2) = -Real.cos (θ / 2) := by sorry
