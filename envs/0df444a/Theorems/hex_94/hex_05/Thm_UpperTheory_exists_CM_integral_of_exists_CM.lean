-- Prove2me | Theorems.hex_94.hex_05.Thm_UpperTheory_exists_CM_integral_of_exists_CM
-- name    : UpperTheory.exists_CM_integral_of_exists_CM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:12:23.14341+00:00
-- url     : https://prove2.me/theorems/9405aa1f-2fef-5fc4-a7ea-6ff29a8269e1
-- title:
--   Upper Theory: exists CM integral of exists CM
-- statement:
--   The Upper Theory construction uses the exists CM integral of exists CM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsCMIntegralOfExistsCM.lean#L4-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsCMIntegralOfExistsCM.lean#L4-L28

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_e8.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCMIntegralOfExistsCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open NumberField

theorem UpperTheory.exists_CM_integral_of_exists_CM :
    UpperTheory.V.Af.BA.ExCM → UpperTheory.V.Af.BA.ExCMInt := by sorry
