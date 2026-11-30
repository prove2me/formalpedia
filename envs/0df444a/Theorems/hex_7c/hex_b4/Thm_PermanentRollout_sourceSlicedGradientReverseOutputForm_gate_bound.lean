-- Prove2me | Theorems.hex_7c.hex_b4.Thm_PermanentRollout_sourceSlicedGradientReverseOutputForm_gate_bound
-- name    : PermanentRollout.sourceSlicedGradientReverseOutputForm_gate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/7cb4578e-ba5a-4e19-983f-54521b9e3f94
-- title:
--   PermanentRollout.sourceSlicedGradientReverseOutputForm_gate_bound
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
noncomputable section

theorem PermanentRollout.sourceSlicedGradientReverseOutputForm_gate_bound
    {k m : ℕ}
    (circuit : FreeAffineCircuit (Fin m))
    (output : FreeAffineForm (Fin m))
    (W : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (A : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ))
    (i : Fin k) (index : ℕ)
    (hindex : (sourceSlicedGradientReverseOutputForm
      circuit output W A i).gateCoefficients index ≠ 0) :
    index <
      ((ReverseAdjoint.CircuitAdjoint.run circuit output).circuit.substituteInputs
        (sourceSlicedGradientLinearInput W)).program.length := by sorry
