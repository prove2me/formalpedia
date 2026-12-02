-- Prove2me | Theorems.hex_5c.hex_a0.Thm_UnitaryProducts_PaperProof_Spin_general_axis_norm_limit
-- name    : UnitaryProducts.PaperProof.Spin.general_axis_norm_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:21.227789+00:00
-- url     : https://prove2.me/theorems/5ca062d7-45fd-57ce-8972-0a154dd5bfe0
-- title:
--   Spin: general axis norm limit
-- statement:
--   The distance between the paper's discrete and continuous unit axes has
--   its asserted runtime limit at every width in (0,2π).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L302-L338
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L302-L338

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
set_option maxHeartbeats 1000000

theorem UnitaryProducts.PaperProof.Spin.general_axis_norm_limit {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ‖angleAxis (stepAngle ω (θ / (2 * T))) -
      angleAxis (Real.arctan (θ / (ω * T)))‖) atTop
      (𝓝 (|θ| * (1 / (2 * Real.sin (ω / 2)) - 1 / ω))) := by sorry
