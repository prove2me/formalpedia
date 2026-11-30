-- Prove2me | Theorems.hex_63.hex_75.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_X__le_X___f0579b2763dc
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_X__le_X___f0579b2763dc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:55:49.931698+00:00
-- url     : https://prove2.me/theorems/6375b59d-8ece-48a8-bb40-2861fee51f1f
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf X  le X   f0579b2763dc: P2 M Formalism Main Notions Aux Block8 Pf X  le X   f0579b2763dc
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf X  le X   f0579b2763dc construction uses the P2 M Formalism Main Notions Aux Block8 Pf X  le X   f0579b2763dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L34-L43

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

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_X__le_X___f0579b2763dc (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.X' ≤ s.X'' n := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«X'_le_X''» := P2M_Formalism_MainNotions_AuxBlock8_Pf_X__le_X___f0579b2763dc
