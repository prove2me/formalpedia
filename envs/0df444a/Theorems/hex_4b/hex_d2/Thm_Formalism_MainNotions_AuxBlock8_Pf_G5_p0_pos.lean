-- Prove2me | Theorems.hex_4b.hex_d2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_p0_pos
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.p0_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:19:37.10564+00:00
-- url     : https://prove2.me/theorems/4bd2f584-2fbd-50be-8107-20c89fe00d9a
-- title:
--   G5: p0 pos
-- statement:
--   The G5 construction uses the p0 pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean#L180-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean#L180-L184

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.p0_pos (D : D7) (s : Scale) : 0 < s.p0 D.R.k := by sorry
