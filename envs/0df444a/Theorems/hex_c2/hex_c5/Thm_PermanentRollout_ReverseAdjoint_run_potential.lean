-- Prove2me | Theorems.hex_c2.hex_c5.Thm_PermanentRollout_ReverseAdjoint_run_potential
-- name    : PermanentRollout.ReverseAdjoint.run_potential
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.133993+00:00
-- url     : https://prove2.me/theorems/c2c5729b-d50d-42c8-97bd-a72d90e8bd0b
-- title:
--   PermanentRollout.ReverseAdjoint.run_potential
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

theorem PermanentRollout.ReverseAdjoint.run_potential {ι : Type*}
    (circuit : FreeAffineCircuit ι)
    (output : FreeAffineForm ι) (input : ι) :
    (run circuit output).potential circuit.values input =
      MvPolynomial.pderiv input (output.eval circuit.values) := by sorry
