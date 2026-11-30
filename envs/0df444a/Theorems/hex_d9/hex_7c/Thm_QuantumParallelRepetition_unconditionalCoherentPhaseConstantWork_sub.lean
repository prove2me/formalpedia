-- Prove2me | Theorems.hex_d9.hex_7c.Thm_QuantumParallelRepetition_unconditionalCoherentPhaseConstantWork_sub
-- name    : QuantumParallelRepetition.unconditionalCoherentPhaseConstantWork_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:48.052979+00:00
-- url     : https://prove2.me/theorems/d97ce5b4-8cf9-4e19-856d-f0f71d116a6f
-- title:
--   QuantumParallelRepetition.unconditionalCoherentPhaseConstantWork_sub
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

theorem QuantumParallelRepetition.unconditionalCoherentPhaseConstantWork_sub
    {H : Type*} [Fintype H] {B m : ℕ}
    (x y : EuclideanSpace ℂ (H × H))
    (work : EuclideanSpace ℂ (Fin m × Fin m)) :
    dSVDensityRationalPublicBucketCoherentPhaseSigmaState
        B x (fun _ _ _ => work) -
      dSVDensityRationalPublicBucketCoherentPhaseSigmaState
        B y (fun _ _ _ => work) =
      dSVDensityRationalPublicBucketCoherentPhaseSigmaState
        B (x - y) (fun _ _ _ => work) := by sorry
