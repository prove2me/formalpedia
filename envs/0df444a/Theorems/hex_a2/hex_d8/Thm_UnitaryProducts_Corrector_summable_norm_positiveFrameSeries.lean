-- Prove2me | Theorems.hex_a2.hex_d8.Thm_UnitaryProducts_Corrector_summable_norm_positiveFrameSeries
-- name    : UnitaryProducts.Corrector.summable_norm_positiveFrameSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:01.955259+00:00
-- url     : https://prove2.me/theorems/a2d89268-8c48-53af-a316-b75bae992bd9
-- title:
--   Corrector: summable norm positive Frame Series
-- statement:
--   Absolute convergence of the positive operator series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L136-L141
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L136-L141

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
omit [CompleteSpace A]

theorem UnitaryProducts.Corrector.summable_norm_positiveFrameSeries (a : A) (ha : ‖a‖ < 2 * π) :
    Summable (fun n : ℕ ↦ ‖(frameCoeff n : ℂ) • a ^ n‖) := by sorry
