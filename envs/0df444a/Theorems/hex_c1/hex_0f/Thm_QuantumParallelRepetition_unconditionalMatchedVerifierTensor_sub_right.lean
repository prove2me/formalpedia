-- Prove2me | Theorems.hex_c1.hex_0f.Thm_QuantumParallelRepetition_unconditionalMatchedVerifierTensor_sub_right
-- name    : QuantumParallelRepetition.unconditionalMatchedVerifierTensor_sub_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:48.052979+00:00
-- url     : https://prove2.me/theorems/c10f58d7-0590-49db-bb52-673e29cfd187
-- title:
--   QuantumParallelRepetition.unconditionalMatchedVerifierTensor_sub_right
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

theorem QuantumParallelRepetition.unconditionalMatchedVerifierTensor_sub_right
    {s t : Type*} [Fintype s] [Fintype t]
    (x y : EuclideanSpace ℂ s)
    (work : EuclideanSpace ℂ t) :
    unconditionalMatchedVerifierTensor x work -
      unconditionalMatchedVerifierTensor y work =
        unconditionalMatchedVerifierTensor (x - y) work := by sorry
