-- Prove2me | Theorems.hex_a2.hex_99.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_phase_bound
-- name    : UnitaryProducts.PaperProof.Spin.angleAxis_phase_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:50.847175+00:00
-- url     : https://prove2.me/theorems/a2999cd6-12b6-596a-8233-2df313566b6f
-- title:
--   Spin: angle Axis phase bound
-- statement:
--   Changing only the phase of a unit-axis rotation costs at most twice the
--   phase change; the scalar sine and cosine bounds are Mathlib's.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L195-L213
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L195-L213

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.angleAxis_phase_bound (α r t : ℝ) :
    ‖evol (angleAxis α) r - evol (angleAxis α) t‖ ≤ 2 * |r - t| := by sorry
