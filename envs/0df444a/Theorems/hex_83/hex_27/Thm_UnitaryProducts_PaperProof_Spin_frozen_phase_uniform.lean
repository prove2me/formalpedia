-- Prove2me | Theorems.hex_83.hex_27.Thm_UnitaryProducts_PaperProof_Spin_frozen_phase_uniform
-- name    : UnitaryProducts.PaperProof.Spin.frozen_phase_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:16.311245+00:00
-- url     : https://prove2.me/theorems/8327ef65-084a-5aad-a669-fe64a7450019
-- title:
--   Spin: frozen phase uniform
-- statement:
--   Rationalization gives the continuous phase estimate with a constant
--   independent of runtime and precession angle.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L260-L277
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L260-L277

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

theorem UnitaryProducts.PaperProof.Spin.frozen_phase_uniform {ω : ℝ} (hω : 0 < ω) (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) * ‖evol ((ω * T) • X - θ • Z) (1 / 2) -
      evol (angleAxis (Real.arctan (θ / (ω * T)))) (ω * T / 2)‖ ≤ θ ^ 2 / ω := by sorry
