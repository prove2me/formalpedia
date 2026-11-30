-- Prove2me | Theorems.hex_6a.hex_61.Thm_FD1D_FiniteLaw_integral_toMeasure_eq_expect
-- name    : FD1D.FiniteLaw.integral_toMeasure_eq_expect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:33:31.498047+00:00
-- url     : https://prove2.me/theorems/6a6194f6-306e-48f8-b701-9f9f14ee34f0
-- title:
--   Finite Law: integral to Measure eq expect
-- statement:
--   Integration against the associated measure is `FiniteLaw.expect`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L69-L74
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L69-L74

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]

theorem FD1D.FiniteLaw.integral_toMeasure_eq_expect [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : FiniteLaw α) (f : α → ℝ) :
    ∫ x, f x ∂μ.toMeasure = μ.expect f := by sorry
