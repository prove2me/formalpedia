-- Prove2me | Theorems.hex_4b.hex_6e.Thm_FD1D_FiniteLaw_toMeasure_product
-- name    : FD1D.FiniteLaw.toMeasure_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:10.43809+00:00
-- url     : https://prove2.me/theorems/4b6e6aca-6b75-42f1-872b-ce7fc1ee2c14
-- title:
--   Finite Law: to Measure product
-- statement:
--   Finite-law products become ordinary product measures.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L45-L55
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L45-L55

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem FD1D.FiniteLaw.toMeasure_product
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) :
    (μ.product ν).toMeasure = μ.toMeasure.prod ν.toMeasure := by sorry
