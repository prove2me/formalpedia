-- Prove2me | Theorems.hex_d1.hex_f6.Thm_PermanentRollout_freeAffineInstructionRhs_mem_gate_vars
-- name    : PermanentRollout.freeAffineInstructionRhs_mem_gate_vars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/d1f6663e-06a5-4839-8dfe-a495f401eb6f
-- title:
--   PermanentRollout.freeAffineInstructionRhs_mem_gate_vars
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators Topology Pointwise
open Filter Asymptotics
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.freeAffineInstructionRhs_mem_gate_vars
    {k n : ℕ} (instruction : FreeAffineInstruction (Fin k))
    (position : Fin n)
    (hvalid : instruction.referencesBounded position.val)
    (i : Fin n)
    (hi : Sum.inr i ∈
      (freeAffineInstructionRhs (n := n) instruction).vars) :
    i.val < position.val := by sorry
