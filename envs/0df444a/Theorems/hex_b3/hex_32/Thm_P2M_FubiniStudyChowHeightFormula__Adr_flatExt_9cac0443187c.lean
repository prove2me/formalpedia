-- Prove2me | Theorems.hex_b3.hex_32.Thm_P2M_FubiniStudyChowHeightFormula__Adr_flatExt_9cac0443187c
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_flatExt_9cac0443187c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:03.710108+00:00
-- url     : https://prove2.me/theorems/b33215a2-4016-5b42-8f2d-a1dc94849f9a
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr flat Ext 9cac0443187c: P2 M Fubini Study Chow Height Formula  Adr flat Ext 9cac0443187c
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr flat Ext 9cac0443187c construction uses the P2 M Fubini Study Chow Height Formula  Adr flat Ext 9cac0443187c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L128-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L128-L178

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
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
open PowerSeries

theorem P2M_FubiniStudyChowHeightFormula__Adr_flatExt_9cac0443187c (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R)
    (κ : DividedPowers I) : ∃ δ : DividedPowers (I.map (algebraMap R A)), IsDPMorphism κ δ (algebraMap R A) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«flatExt» := P2M_FubiniStudyChowHeightFormula__Adr_flatExt_9cac0443187c
