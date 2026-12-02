-- Prove2me | Theorems.hex_cc.hex_1d.Thm_UnitaryProducts_Prose_unitary_difference_norm
-- name    : UnitaryProducts.Prose.unitary_difference_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:56.128231+00:00
-- url     : https://prove2.me/theorems/cc1d1e98-373a-5ae4-9f2d-640e8e815d02
-- title:
--   Prose: unitary difference norm
-- statement:
--   Section 4, Theorem 4.2 proof, first equality in the unit-split chain:
--   left multiplication by `U†` turns the difference into `U†V-1` without changing its norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L65-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L65-L70

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.unitary_difference_norm {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (U : unitary A) (V : A) :
    ‖V - (U : A)‖ = ‖star (U : A) * V - 1‖ := by sorry
