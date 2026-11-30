-- Prove2me | Theorems.hex_62.hex_76.Thm_PI_SmithWork_Eqv_mul_left
-- name    : PI.SmithWork.Eqv.mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:25:22.823235+00:00
-- url     : https://prove2.me/theorems/62769162-4007-43d2-90f2-05fa2235f7f7
-- title:
--   Eqv: mul left
-- statement:
--   The Eqv construction uses the mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L25-L26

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

theorem PI.SmithWork.Eqv.mul_left {A B U : Matrix ι ι R} (h : Eqv A B) (hU : IsUnit U) : Eqv A (U * B) := by sorry
