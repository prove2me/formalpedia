-- Prove2me | Theorems.hex_c4.hex_87.Thm_PI_SmithWork_exists_col_gcd
-- name    : PI.SmithWork.exists_col_gcd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:53:56.099134+00:00
-- url     : https://prove2.me/theorems/c4876d33-3c51-5d31-91cc-421467020d6d
-- title:
--   Smith Work: exists col gcd
-- statement:
--   The Smith Work construction uses the exists col gcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/ExistsMoveRow.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/ExistsMoveRow.lean#L66-L79

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Definitions.hex_d9.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_ExistsMoveRow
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
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PI.SmithWork.exists_col_gcd (B : Matrix ι ι R) (i j a : ι) (hij : i ≠ j) (h0 : B a i ≠ 0) :
    ∃ V : Matrix ι ι R, IsUnit V ∧ (B * V) a i ∣ B a i ∧ (B * V) a i ∣ B a j := by sorry
