-- Prove2me | Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
-- name    : PI.SmithWork.blk_zero_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:24:00.314496+00:00
-- url     : https://prove2.me/theorems/8d8cdd88-dc04-40c0-b2f9-4dc185de0714
-- title:
--   Smith Work: blk zero zero
-- statement:
--   The Smith Work construction uses the blk zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L65-L65

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
variable {n : ℕ}

theorem PI.SmithWork.blk_zero_zero (b : R) (D : Matrix (Fin n) (Fin n) R) : blk b D 0 0 = b := by sorry

attribute [defeq] PI.SmithWork.blk_zero_zero
