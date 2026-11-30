-- Prove2me | Theorems.hex_70.hex_bb.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:17:57.050154+00:00
-- url     : https://prove2.me/theorems/70bbf925-895e-5668-b199-5cc672c46275
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Ext DP of eq 17840e5d4891: P2 M Fubini Study Chow Height Formula  Adr Ext DP of eq 17840e5d4891
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Ext DP of eq 17840e5d4891 construction uses the P2 M Fubini Study Chow Height Formula  Adr Ext DP of eq 17840e5d4891 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L18-L22

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}

theorem P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891 {κ : DividedPowers I} {f : R →+* B} {δ : DividedPowers J} {J' : Ideal B}
    (δ' : DividedPowers J') (h : J' = J ⊔ I.map f) (h₁ : IsDPMorphism δ δ' (RingHom.id B))
    (h₂ : IsDPMorphism κ δ' f) : ExtDP κ f δ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«ExtDP».«of_eq» := P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
