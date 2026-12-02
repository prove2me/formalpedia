-- Prove2me | Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
-- name    : UnitaryProducts.Corrector.frameLip_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:04.044237+00:00
-- url     : https://prove2.me/theorems/ab4637f2-f39e-5dc3-836d-6cbea5b354e8
-- title:
--   Corrector: frame Lip nonneg
-- statement:
--   Every term of its derivative majorant is nonnegative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L84-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L84-L86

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

theorem UnitaryProducts.Corrector.frameLip_nonneg {w : ℝ} (hw0 : 0 ≤ w) : 0 ≤ frameLip w := by sorry
