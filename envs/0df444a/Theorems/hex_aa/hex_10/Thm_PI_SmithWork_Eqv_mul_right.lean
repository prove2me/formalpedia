-- Prove2me | Theorems.hex_aa.hex_10.Thm_PI_SmithWork_Eqv_mul_right
-- name    : PI.SmithWork.Eqv.mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:25:21.768053+00:00
-- url     : https://prove2.me/theorems/aa102f63-9863-56fc-92d8-43d4cfb4d3c5
-- title:
--   Eqv: mul right
-- statement:
--   The Eqv construction uses the mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L28-L29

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

theorem PI.SmithWork.Eqv.mul_right {A B V : Matrix ι ι R} (h : Eqv A B) (hV : IsUnit V) : Eqv A (B * V) := by sorry
