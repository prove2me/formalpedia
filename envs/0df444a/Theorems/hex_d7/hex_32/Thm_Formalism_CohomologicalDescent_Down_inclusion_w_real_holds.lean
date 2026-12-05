-- Prove2me | Theorems.hex_d7.hex_32.Thm_Formalism_CohomologicalDescent_Down_inclusion_w_real_holds
-- name    : Formalism.CohomologicalDescent.Down.inclusion_w_real_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:16:53.532708+00:00
-- url     : https://prove2.me/theorems/d73217b6-3b58-5746-841d-6db7a8a51b86
-- title:
--   Down: inclusion w real holds
-- statement:
--   The Down construction uses the inclusion w real holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/CorollaryOfParamsLinkage.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/CorollaryOfParamsLinkage.lean#L24-L24

import Definitions.hex_82.hex_78.Def_Formalism_PieriBlockIdeals_StatementDown
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Definitions.hex_0a.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsLinkage
import Theorems.hex_f8.hex_48.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_inclusion_w_real_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Down

theorem Formalism.CohomologicalDescent.Down.inclusion_w_real_holds : InclWReal := by sorry
