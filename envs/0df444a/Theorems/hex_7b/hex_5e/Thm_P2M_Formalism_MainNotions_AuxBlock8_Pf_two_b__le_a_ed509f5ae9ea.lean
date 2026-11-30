-- Prove2me | Theorems.hex_7b.hex_5e.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:54:44.51805+00:00
-- url     : https://prove2.me/theorems/7b5e0d84-dffa-44cd-9bce-521c38fbe9f2
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf two b  le a ed509f5ae9ea: P2 M Formalism Main Notions Aux Block8 Pf two b  le a ed509f5ae9ea
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf two b  le a ed509f5ae9ea construction uses the P2 M Formalism Main Notions Aux Block8 Pf two b  le a ed509f5ae9ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L89-L97

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea (s : Scale) : 2 * s.b' ≤ s.a := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«two_b'_le_a» := P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
