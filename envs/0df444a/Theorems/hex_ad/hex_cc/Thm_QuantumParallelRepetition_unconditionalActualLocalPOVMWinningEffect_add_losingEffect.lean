-- Prove2me | Theorems.hex_ad.hex_cc.Thm_QuantumParallelRepetition_unconditionalActualLocalPOVMWinningEffect_add_losingEffect
-- name    : QuantumParallelRepetition.unconditionalActualLocalPOVMWinningEffect_add_losingEffect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:48.934586+00:00
-- url     : https://prove2.me/theorems/adccc7a8-b0ff-4fff-8e47-52d2e8767cc9
-- title:
--   QuantumParallelRepetition.unconditionalActualLocalPOVMWinningEffect_add_losingEffect
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | QuantumParallelRepetition | external Lean 4.33.1 validation; bundle SHA256 d8765170d1380c2591d50d87f9ea8fe3c5625537d968525072fc32b227592634

import Mathlib
import Definitions.hex_17.hex_05.Def_QuantumParallelRepetition
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open QuantumParallelRepetition
open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open Complex Matrix Finset
noncomputable section
open WithLp
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

theorem QuantumParallelRepetition.unconditionalActualLocalPOVMWinningEffect_add_losingEffect
    {X Y A B s t : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    (G : Game X Y A B) (PA : POVM A s) (PB : POVM B t)
    (x : X) (y : Y) :
    directDSVActualLocalPOVMWinningEffect G PA PB x y +
      unconditionalActualLocalPOVMLosingEffect G PA PB x y = 1 := by sorry
