-- Prove2me | Theorems.hex_85.hex_bd.Thm_UnitaryProducts_PaperProof_Spin_step_power_uniform
-- name    : UnitaryProducts.PaperProof.Spin.step_power_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:12.396881+00:00
-- url     : https://prove2.me/theorems/85bd22ae-7c3e-57f0-bc75-83917472ed20
-- title:
--   Spin: step power uniform
-- statement:
--   The exact step phase and the group law turn its quadratic phase error
--   into a power estimate with one constant for every integer runtime T ≥ 1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L217-L242
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L217-L242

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

theorem UnitaryProducts.PaperProof.Spin.step_power_uniform {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    ∃ C > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∀ T : ℕ, 0 < T →
      (T : ℝ) * ‖step ω (θ / (2 * T)) ^ T -
        evol (angleAxis (stepAngle ω (θ / (2 * T)))) ((T : ℝ) * (ω / 2))‖ ≤
          C * θ ^ 2 := by sorry
