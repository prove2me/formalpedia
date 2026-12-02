-- Prove2me | Theorems.hex_93.hex_53.Thm_UnitaryProducts_Corrector_frameBound_zero
-- name    : UnitaryProducts.Corrector.frameBound_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:29.758483+00:00
-- url     : https://prove2.me/theorems/93531ffa-02b4-58d7-8a0f-0fb05212983f
-- title:
--   Corrector: frame Bound zero
-- statement:
--   The constant term is the Basel partial-fraction sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L46-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L46-L50

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameBound_zero : frameBound 0 = 1 / 12 := by sorry
