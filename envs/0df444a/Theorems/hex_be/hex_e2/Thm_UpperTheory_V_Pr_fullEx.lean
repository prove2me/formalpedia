-- Prove2me | Theorems.hex_be.hex_e2.Thm_UpperTheory_V_Pr_fullEx
-- name    : UpperTheory.V.Pr.fullEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:40.727949+00:00
-- url     : https://prove2.me/theorems/bee2ef01-2f48-59cf-bcd7-eb7c243758f9
-- title:
--   Pr: full Ex
-- statement:
--   The Pr construction uses the full Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FullEx.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FullEx.lean#L142-L144

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExpSums
import Definitions.hex_43.hex_f3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleCoverForms
import Definitions.hex_25.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FullEx
import Theorems.hex_7b.hex_3c.Thm_UpperTheory_Reformulated_B_StronglyIrreducibleFreeRatios_fullEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Matrix

theorem UpperTheory.V.Pr.fullEx :
    UpperTheory.V.Pr.FullEx := by sorry
