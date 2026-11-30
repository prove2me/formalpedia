-- Prove2me | Theorems.hex_c9.hex_7f.Thm_PermanentRollout_ReverseAdjoint_CircuitAdjoint_step_realizes
-- name    : PermanentRollout.ReverseAdjoint.CircuitAdjoint.step_realizes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.782607+00:00
-- url     : https://prove2.me/theorems/c97f0444-5391-4509-a217-574eae19ebf6
-- title:
--   PermanentRollout.ReverseAdjoint.CircuitAdjoint.step_realizes
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
noncomputable section
open scoped BigOperators
open PermanentRollout.ReverseAdjoint
open PermanentRollout.ReverseAdjoint.CircuitAdjoint

theorem PermanentRollout.ReverseAdjoint.CircuitAdjoint.step_realizes {ι : Type*}
    (state : CircuitAdjoint ι) (adjoints : ReverseAdjoint ι)
    (sourceValues : Array (MvPolynomial ι ℂ))
    (instruction : FreeAffineInstruction ι × ℕ)
    (hposition : instruction.2 < state.sourceLength)
    (hvalid : instruction.1.referencesBounded instruction.2)
    (hforward : ∀ gate, gate < state.sourceLength →
      state.circuit.values.getD gate 0 = sourceValues.getD gate 0)
    (hinput : ∀ input,
      (state.inputAdjoints input).eval state.circuit.values =
        adjoints.inputAdjoints input)
    (hgate : ∀ gate,
      (state.gateAdjoints gate).eval state.circuit.values =
        adjoints.gateAdjoints gate) :
    (∀ gate, gate < state.sourceLength →
      (step state instruction).circuit.values.getD gate 0 =
        sourceValues.getD gate 0) ∧
    (∀ input,
      ((step state instruction).inputAdjoints input).eval
        (step state instruction).circuit.values =
          (ReverseAdjoint.step sourceValues adjoints
            instruction).inputAdjoints input) ∧
    (∀ gate,
      ((step state instruction).gateAdjoints gate).eval
        (step state instruction).circuit.values =
          (ReverseAdjoint.step sourceValues adjoints
            instruction).gateAdjoints gate) := by sorry
