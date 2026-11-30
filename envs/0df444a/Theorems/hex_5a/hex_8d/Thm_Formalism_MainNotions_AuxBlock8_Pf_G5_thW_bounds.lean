-- Prove2me | Theorems.hex_5a.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thW_bounds
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.thW_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:50:32.987992+00:00
-- url     : https://prove2.me/theorems/5a8d317f-a7d9-4b05-bce4-93185ec0b77b
-- title:
--   G5: th W bounds
-- statement:
--   The G5 construction uses the th W bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SummableAndTsumLeTwoMulDivOfLeDivPow.lean#L185-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SummableAndTsumLeTwoMulDivOfLeDivPow.lean#L185-L192

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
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

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.thW_bounds (D : D7) (s : Scale) : 0 < thW D s ∧ thW D s ≤ 1 / 5 := by sorry
