-- Prove2me | Theorems.hex_6e.hex_1d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:55:38.02168+00:00
-- url     : https://prove2.me/theorems/6e1d4bd3-b024-4a38-8a1b-616ab575b242
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf sc w   nonneg 20e004c37e91: P2 M Formalism Main Notions Aux Block8 Pf sc w   nonneg 20e004c37e91
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf sc w   nonneg 20e004c37e91 construction uses the P2 M Formalism Main Notions Aux Block8 Pf sc w   nonneg 20e004c37e91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L26-L28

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

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91 (s : Scale) (n : ℕ) : 0 ≤ s.w'' n := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«sc_w''_nonneg» := P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91
