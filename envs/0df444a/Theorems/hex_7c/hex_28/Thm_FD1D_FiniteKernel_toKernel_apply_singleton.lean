-- Prove2me | Theorems.hex_7c.hex_28.Thm_FD1D_FiniteKernel_toKernel_apply_singleton
-- name    : FD1D.FiniteKernel.toKernel_apply_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:12.072853+00:00
-- url     : https://prove2.me/theorems/7c28a19a-e2f4-467b-8d43-bc2094c9c088
-- title:
--   Finite Kernel: to Kernel apply singleton
-- statement:
--   A finite kernel's measure-valued row has the prescribed transition mass.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L87-L90
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L87-L90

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

theorem FD1D.FiniteKernel.toKernel_apply_singleton [MeasurableSpace α]
    [MeasurableSingletonClass α] (K : FiniteKernel α) (x y : α) :
    K.toKernel x ({y} : Set α) = ENNReal.ofReal (K x y) := by sorry
