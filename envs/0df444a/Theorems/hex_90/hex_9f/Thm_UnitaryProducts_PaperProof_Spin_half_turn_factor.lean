-- Prove2me | Theorems.hex_90.hex_9f.Thm_UnitaryProducts_PaperProof_Spin_half_turn_factor
-- name    : UnitaryProducts.PaperProof.Spin.half_turn_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:30.72516+00:00
-- url     : https://prove2.me/theorems/909f2187-9bfe-590e-a209-8ccf19c57cd4
-- title:
--   Spin: half turn factor
-- statement:
--   At width π every sample is the half-turn about its equatorial field axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean#L49-L53
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinProse.lean#L49-L53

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

theorem UnitaryProducts.PaperProof.Spin.half_turn_factor (θ s : ℝ) :
    evol (family π θ s) 1 = (-I) • axis (θ * s) := by sorry
