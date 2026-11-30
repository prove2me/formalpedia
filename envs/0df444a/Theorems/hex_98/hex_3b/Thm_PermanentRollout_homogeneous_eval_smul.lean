-- Prove2me | Theorems.hex_98.hex_3b.Thm_PermanentRollout_homogeneous_eval_smul
-- name    : PermanentRollout.homogeneous_eval_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:35.41423+00:00
-- url     : https://prove2.me/theorems/983bf5a6-4ee9-4491-a32c-7cadb766858d
-- title:
--   PermanentRollout.homogeneous_eval_smul
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
noncomputable section
open scoped BigOperators LinearAlgebra.Projectivization

theorem PermanentRollout.homogeneous_eval_smul {m e : ℕ}
    (f : MvPolynomial (Fin m) ℂ) (hf : f.IsHomogeneous e)
    (a : ℂ) (v : Fin m → ℂ) :
    MvPolynomial.eval (a • v) f = a ^ e * MvPolynomial.eval v f := by sorry
