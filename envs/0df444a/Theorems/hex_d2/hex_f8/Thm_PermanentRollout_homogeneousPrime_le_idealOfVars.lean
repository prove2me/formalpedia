-- Prove2me | Theorems.hex_d2.hex_f8.Thm_PermanentRollout_homogeneousPrime_le_idealOfVars
-- name    : PermanentRollout.homogeneousPrime_le_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:34.673665+00:00
-- url     : https://prove2.me/theorems/d2f8208e-cb10-44f3-89e3-705a1005bd7a
-- title:
--   PermanentRollout.homogeneousPrime_le_idealOfVars
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.homogeneousPrime_le_idealOfVars {t : ℕ}
    (P : Ideal (MvPolynomial (Fin t) ℂ)) (hP : P.IsPrime)
    (hhomogeneous : P.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin t) ℂ)) :
    P ≤ MvPolynomial.idealOfVars (Fin t) ℂ := by sorry
