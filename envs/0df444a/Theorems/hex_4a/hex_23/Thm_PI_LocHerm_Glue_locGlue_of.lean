-- Prove2me | Theorems.hex_4a.hex_23.Thm_PI_LocHerm_Glue_locGlue_of
-- name    : PI.LocHerm.Glue.locGlue_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:00:29.708736+00:00
-- url     : https://prove2.me/theorems/4a23e38b-826d-413a-be7d-9d42e5f7aed0
-- title:
--   Glue: loc Glue of
-- statement:
--   The Glue construction uses the loc Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/LocGlueOf.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/LocGlueOf.lean#L7-L8

import Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero
import Definitions.hex_57.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_RieszRepresentationHolds
import Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
import Definitions.hex_76.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LocHerm PI.LocHerm.Glue

theorem PI.LocHerm.Glue.locGlue_of (hO : PI.LocHerm.LocOProj) : PI.LocHerm.LocGlue := by sorry
