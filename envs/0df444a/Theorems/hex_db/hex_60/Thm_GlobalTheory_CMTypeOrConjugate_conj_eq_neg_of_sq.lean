-- Prove2me | Theorems.hex_db.hex_60.Thm_GlobalTheory_CMTypeOrConjugate_conj_eq_neg_of_sq
-- name    : GlobalTheory.CMTypeOrConjugate.conj_eq_neg_of_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:45.665533+00:00
-- url     : https://prove2.me/theorems/db60ccda-57c7-55e1-b048-5966ab7b7b4d
-- title:
--   CMType Or Conjugate: conj eq neg of sq
-- statement:
--   The CMType Or Conjugate construction uses the conj eq neg of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrInPsiConjugate.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrInPsiConjugate.lean#L10-L20

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrInPsiConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMTypeOrConjugate
open NumberField

theorem GlobalTheory.CMTypeOrConjugate.conj_eq_neg_of_sq {z : ℂ} {d : ℕ} (hd : 0 < d) (hz : z ^ 2 = -(d : ℂ)) :
    starRingEnd ℂ z = -z := by sorry
