-- Prove2me | Theorems.hex_6c.hex_8a.Thm_PI_SmithWork_addCol_apply
-- name    : PI.SmithWork.addCol_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:47.077065+00:00
-- url     : https://prove2.me/theorems/6c8a16f4-8258-5f29-86c3-b285d9f1c33c
-- title:
--   Smith Work: add Col apply
-- statement:
--   The Smith Work construction uses the add Col apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L46-L49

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PI.SmithWork.addCol_apply (s : ι → R) (i : ι) (B : Matrix ι ι R) (a c : ι) :
    (B * (1 + vecMulVec (Pi.single i 1) s)) a c = B a c + B a i * s c := by sorry
