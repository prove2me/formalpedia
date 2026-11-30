-- Prove2me | Theorems.hex_a0.hex_68.Thm_PI_SmithWork_exists_row_gcd
-- name    : PI.SmithWork.exists_row_gcd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:26:59.413865+00:00
-- url     : https://prove2.me/theorems/a068bd2d-f8d5-5417-8c49-8526640aef59
-- title:
--   Smith Work: exists row gcd
-- statement:
--   The Smith Work construction uses the exists row gcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/ExistsMoveRow.lean#L40-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/ExistsMoveRow.lean#L40-L64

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

theorem PI.SmithWork.exists_row_gcd (B : Matrix ι ι R) (i j c : ι) (hij : i ≠ j) (h0 : B i c ≠ 0) :
    ∃ U : Matrix ι ι R, IsUnit U ∧ (U * B) i c ∣ B i c ∧ (U * B) i c ∣ B j c := by sorry
