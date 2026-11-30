-- Prove2me | Theorems.hex_61.hex_32.Thm_PermanentRollout_ReverseAdjoint_CircuitAdjoint_affine_inputAdjoints_eval
-- name    : PermanentRollout.ReverseAdjoint.CircuitAdjoint.affine_inputAdjoints_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.133993+00:00
-- url     : https://prove2.me/theorems/61327450-ed87-419a-ab05-0636728729b4
-- title:
--   PermanentRollout.ReverseAdjoint.CircuitAdjoint.affine_inputAdjoints_eval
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

theorem PermanentRollout.ReverseAdjoint.CircuitAdjoint.affine_inputAdjoints_eval {ι : Type*}
    (state : CircuitAdjoint ι) (position : ℕ)
    (form : FreeAffineForm ι) (input : ι) :
    ((state.affine position form).inputAdjoints input).eval
        (state.affine position form).circuit.values =
      (state.inputAdjoints input).eval state.circuit.values +
        MvPolynomial.C (form.inputCoefficients input) *
          (state.gateAdjoints position).eval state.circuit.values := by sorry
