-- Prove2me | Theorems.hex_db.hex_30.Thm_UnitaryProducts_Prose_norm_adL_apply_le_twice
-- name    : UnitaryProducts.Prose.norm_adL_apply_le_twice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:52.57235+00:00
-- url     : https://prove2.me/theorems/db30ed5a-5d79-5631-9ab8-0c69047a561c
-- title:
--   Prose: norm ad L apply le twice
-- statement:
--   Section 4, the commutator norm estimate used in every three-link term.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L518-L519
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L518-L519

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Prose.norm_adL_apply_le_twice (D X : 𝕄) : ‖adL D X‖ ≤ 2 * ‖D‖ * ‖X‖ := by sorry
