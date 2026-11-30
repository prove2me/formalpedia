-- Prove2me | Theorems.hex_6e.hex_04.Thm_PermanentRollout_ReverseAdjoint_appendReverseProducts_eval_form
-- name    : PermanentRollout.ReverseAdjoint.appendReverseProducts_eval_form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.133993+00:00
-- url     : https://prove2.me/theorems/6e041de8-efcd-46be-8d0a-5c26d525b4fc
-- title:
--   PermanentRollout.ReverseAdjoint.appendReverseProducts_eval_form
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

theorem PermanentRollout.ReverseAdjoint.appendReverseProducts_eval_form {ι : Type*}
    (circuit : FreeAffineCircuit ι) (adjoint : FreeAffineForm ι)
    (left right : ℕ)
    (hadjoint : ∀ index, adjoint.gateCoefficients index ≠ 0 →
      index < circuit.program.length)
    (hleft : left < circuit.program.length)
    (hright : right < circuit.program.length)
    (form : FreeAffineForm ι)
    (hform : ∀ index, form.gateCoefficients index ≠ 0 →
      index < circuit.program.length) :
    form.eval (appendReverseProducts circuit adjoint left right
      hadjoint hleft hright).values = form.eval circuit.values := by sorry
