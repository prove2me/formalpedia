-- Prove2me | Theorems.hex_5e.hex_43.Thm_UnitaryProducts_PaperProof_Spin_step_phase_axis
-- name    : UnitaryProducts.PaperProof.Spin.step_phase_axis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:50.918152+00:00
-- url     : https://prove2.me/theorems/5e43244d-3ea9-54b7-bc81-436c61fee0b4
-- title:
--   Spin: step phase axis
-- statement:
--   The exact general-width normal form S = exp(-i ξ N), with ξ the
--   principal phase and N the paper's normalized X-Z combination.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L122-L151
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L122-L151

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

theorem UnitaryProducts.PaperProof.Spin.step_phase_axis {ω ε : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π)
    (hc : 0 < Real.cos ε) :
    step ω ε = evol (angleAxis (stepAngle ω ε)) (stepPhase ω ε) := by sorry
