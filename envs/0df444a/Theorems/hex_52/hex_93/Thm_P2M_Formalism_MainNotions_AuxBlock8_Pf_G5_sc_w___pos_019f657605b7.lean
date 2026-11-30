-- Prove2me | Theorems.hex_52.hex_93.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:08:58.978058+00:00
-- url     : https://prove2.me/theorems/52938826-02ed-5f05-b306-d3ecff86fb90
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf G5 sc w   pos 019f657605b7: P2 M Formalism Main Notions Aux Block8 Pf G5 sc w   pos 019f657605b7
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf G5 sc w   pos 019f657605b7 construction uses the P2 M Formalism Main Notions Aux Block8 Pf G5 sc w   pos 019f657605b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SummableAndTsumLeTwoMulDivOfLeDivPow.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SummableAndTsumLeTwoMulDivOfLeDivPow.lean#L24-L28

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

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7 (s : Scale) (n : ℕ) (hn : 1 ≤ n) : 0 < s.w'' n := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«G5».«sc_w''_pos» := P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7
