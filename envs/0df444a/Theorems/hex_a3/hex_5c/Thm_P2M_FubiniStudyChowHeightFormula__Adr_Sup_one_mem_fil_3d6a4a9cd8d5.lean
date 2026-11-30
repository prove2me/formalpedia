-- Prove2me | Theorems.hex_a3.hex_5c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_one_mem_fil_3d6a4a9cd8d5
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Sup_one_mem_fil_3d6a4a9cd8d5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:02.988903+00:00
-- url     : https://prove2.me/theorems/a35cbdc8-5631-543c-9dc9-cfdb231f475a
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Sup one mem fil 3d6a4a9cd8d5: P2 M Fubini Study Chow Height Formula  Adr Sup one mem fil 3d6a4a9cd8d5
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Sup one mem fil 3d6a4a9cd8d5 construction uses the P2 M Fubini Study Chow Height Formula  Adr Sup one mem fil 3d6a4a9cd8d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L14-L15

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}

theorem P2M_FubiniStudyChowHeightFormula__Adr_Sup_one_mem_fil_3d6a4a9cd8d5 (δ : DividedPowers J) : (1 : B) ∈ fil δ 0 := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Sup».«one_mem_fil» := P2M_FubiniStudyChowHeightFormula__Adr_Sup_one_mem_fil_3d6a4a9cd8d5
