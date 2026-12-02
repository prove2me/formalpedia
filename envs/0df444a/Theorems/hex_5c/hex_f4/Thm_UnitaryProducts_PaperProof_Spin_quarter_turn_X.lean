-- Prove2me | Theorems.hex_5c.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_quarter_turn_X
-- name    : UnitaryProducts.PaperProof.Spin.quarter_turn_X
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:31.056402+00:00
-- url     : https://prove2.me/theorems/5cf414c9-0941-5ff5-af70-f99f7d7aa82a
-- title:
--   Spin: quarter turn X
-- statement:
--   The quarter-turn formula used to multiply the symmetric half-turn step.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L759-L770
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L759-L770

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.quarter_turn_X :
    evol X (π / 4) = (Real.sqrt 2)⁻¹ • (1 - I • X) := by sorry
