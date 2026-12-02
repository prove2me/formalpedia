-- Prove2me | Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
-- name    : UnitaryProducts.Corrector.frameBound_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:05.126288+00:00
-- url     : https://prove2.me/theorems/4c160e4b-8eb3-5a6f-a70b-6e2b759e9f2b
-- title:
--   Corrector: frame Bound nonneg
-- statement:
--   Every term of the scalar majorant is nonnegative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L80-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L80-L81

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.Corrector.frameBound_nonneg {w : ℝ} (hw0 : 0 ≤ w) : 0 ≤ frameBound w := by sorry
