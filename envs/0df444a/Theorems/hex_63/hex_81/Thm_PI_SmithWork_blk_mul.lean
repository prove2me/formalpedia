-- Prove2me | Theorems.hex_63.hex_81.Thm_PI_SmithWork_blk_mul
-- name    : PI.SmithWork.blk_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:52.759205+00:00
-- url     : https://prove2.me/theorems/6381fcce-683c-5691-bc5b-5245d2eaec87
-- title:
--   Smith Work: blk mul
-- statement:
--   The Smith Work construction uses the blk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L73-L77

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

theorem PI.SmithWork.blk_mul (b b' : R) (D D' : Matrix (Fin n) (Fin n) R) :
    blk b D * blk b' D' = blk (b * b') (D * D') := by sorry
