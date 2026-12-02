-- Prove2me | Theorems.hex_67.hex_4c.Thm_UnitaryProducts_PaperProof_Spin_consecutive_half_turns_commute_iff
-- name    : UnitaryProducts.PaperProof.Spin.consecutive_half_turns_commute_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:27:28.62221+00:00
-- url     : https://prove2.me/theorems/674c9c23-272f-546c-9380-58e6dae47636
-- title:
--   Spin: consecutive half turns commute iff
-- statement:
--   Consecutive sampled half-turns fail to commute unless the sine of the
--   angular increment vanishes, exactly as stated after Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean#L57-L62
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean#L57-L62

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_dd.hex_4f.Def_UnitaryProducts_PaperProof_SpinProse
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Real Matrix
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.consecutive_half_turns_commute_iff (θ : ℝ) (T j : ℕ) :
    Commute (evol (family π θ (j / T)) 1)
      (evol (family π θ ((j + 1) / T)) 1) ↔ Real.sin (θ / T) = 0 := by sorry
