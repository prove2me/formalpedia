-- Prove2me | Theorems.hex_d4.hex_cc.Thm_FD1D_FiniteKernel_integral_toKernel
-- name    : FD1D.FiniteKernel.integral_toKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:39.722765+00:00
-- url     : https://prove2.me/theorems/d4cc5502-482b-42b4-b4f0-2b8f064372a0
-- title:
--   Finite Kernel: integral to Kernel
-- statement:
--   Integrating one finite-kernel row agrees with its elementary weighted sum.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L94-L98
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L94-L98

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteKernel
variable {α : Type*} [Fintype α]

theorem FD1D.FiniteKernel.integral_toKernel [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : FiniteKernel α) (x : α) (f : α → ℝ) :
    ∫ y, f y ∂K.toKernel x = ∑ y, K x y * f y := by sorry
