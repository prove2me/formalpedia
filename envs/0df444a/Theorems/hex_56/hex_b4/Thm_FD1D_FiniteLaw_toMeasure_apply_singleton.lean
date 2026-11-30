-- Prove2me | Theorems.hex_56.hex_b4.Thm_FD1D_FiniteLaw_toMeasure_apply_singleton
-- name    : FD1D.FiniteLaw.toMeasure_apply_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:27.144051+00:00
-- url     : https://prove2.me/theorems/56b4b836-63c9-4065-8603-6877f8cb36c7
-- title:
--   Finite Law: to Measure apply singleton
-- statement:
--   The Finite Law construction uses the to Measure apply singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L53-L58
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L53-L58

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

theorem FD1D.FiniteLaw.toMeasure_apply_singleton [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : FiniteLaw α) (x : α) :
    μ.toMeasure ({x} : Set α) = ENNReal.ofReal (μ.mass x) := by sorry
