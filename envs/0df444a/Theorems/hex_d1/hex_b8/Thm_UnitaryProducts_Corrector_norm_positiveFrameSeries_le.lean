-- Prove2me | Theorems.hex_d1.hex_b8.Thm_UnitaryProducts_Corrector_norm_positiveFrameSeries_le
-- name    : UnitaryProducts.Corrector.norm_positiveFrameSeries_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:19.744147+00:00
-- url     : https://prove2.me/theorems/d1b825d6-b50f-5995-bf50-e208cd525ca8
-- title:
--   Corrector: norm positive Frame Series le
-- statement:
--   The positive algebra series is bounded by its scalar majorant.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L145-L153
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L145-L153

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

theorem UnitaryProducts.Corrector.norm_positiveFrameSeries_le {a : A} {w : ℝ} (ha : ‖a‖ ≤ w) (hw : w < 2 * π) :
    ‖positiveFrameSeries a‖ ≤ frameBound w := by sorry
