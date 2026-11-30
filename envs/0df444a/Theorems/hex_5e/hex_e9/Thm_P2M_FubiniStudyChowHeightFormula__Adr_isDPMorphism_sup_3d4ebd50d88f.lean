-- Prove2me | Theorems.hex_5e.hex_e9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_isDPMorphism_sup_3d4ebd50d88f
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_isDPMorphism_sup_3d4ebd50d88f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:01.496364+00:00
-- url     : https://prove2.me/theorems/5ee99646-5363-55bc-87ac-86a77dc4054f
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr is DPMorphism sup 3d4ebd50d88f: P2 M Fubini Study Chow Height Formula  Adr is DPMorphism sup 3d4ebd50d88f
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr is DPMorphism sup 3d4ebd50d88f construction uses the P2 M Fubini Study Chow Height Formula  Adr is DPMorphism sup 3d4ebd50d88f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L106-L120

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_isDPMorphism_sup_3d4ebd50d88f (κ : DividedPowers I) (δ : DividedPowers J) (f : R →+* B) (δ' : DividedPowers J')
    (hJ : J' = J ⊔ I.map f) (h₁ : IsDPMorphism δ δ' (RingHom.id B)) (h₂ : IsDPMorphism κ δ' f)
    (θ : DividedPowers L) (g : B →+* C) (k₁ : IsDPMorphism δ θ g) (k₂ : IsDPMorphism κ θ (g.comp f)) :
    IsDPMorphism δ' θ g := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«isDPMorphism_sup» := P2M_FubiniStudyChowHeightFormula__Adr_isDPMorphism_sup_3d4ebd50d88f
