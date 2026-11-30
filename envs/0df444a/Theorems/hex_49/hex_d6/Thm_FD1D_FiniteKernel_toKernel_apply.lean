-- Prove2me | Theorems.hex_49.hex_d6.Thm_FD1D_FiniteKernel_toKernel_apply
-- name    : FD1D.FiniteKernel.toKernel_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:32:29.450099+00:00
-- url     : https://prove2.me/theorems/49d65512-fe69-5331-b92b-b9bbd250726c
-- title:
--   Finite Kernel: to Kernel apply
-- statement:
--   The Finite Kernel construction uses the to Kernel apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L150-L153
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L150-L153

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
open FD1D.FiniteKernel
variable {α : Type*} [Fintype α]

theorem FD1D.FiniteKernel.toKernel_apply [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : FiniteKernel α) (x : α) :
    K.toKernel x = (K.rowLaw x).toMeasure := by sorry

attribute [defeq] FD1D.FiniteKernel.toKernel_apply
