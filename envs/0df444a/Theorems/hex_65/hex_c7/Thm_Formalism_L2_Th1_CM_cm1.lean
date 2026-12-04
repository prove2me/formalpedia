-- Prove2me | Theorems.hex_65.hex_c7.Thm_Formalism_L2_Th1_CM_cm1
-- name    : Formalism.L2.Th1.CM.cm1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:40:25.422484+00:00
-- url     : https://prove2.me/theorems/65c71b28-cec6-5014-a670-a65522891274
-- title:
--   CM: cm1
-- statement:
--   The CM construction uses the cm1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/CMGoodModels/CmAll.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/CMGoodModels/CmAll.lean#L9-L9

import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Definitions.hex_86.hex_a4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgStatus
import Definitions.hex_1e.hex_01.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CmAllOf
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Theorems.hex_e4.hex_bb.Thm_ReciprocityTheory_ChartRestriction_L1_cm1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.CM

theorem Formalism.L2.Th1.CM.cm1 : JInvariantIntegrality := by sorry
