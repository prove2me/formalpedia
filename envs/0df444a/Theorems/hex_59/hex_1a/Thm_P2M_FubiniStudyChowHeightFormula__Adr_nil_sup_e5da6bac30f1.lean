-- Prove2me | Theorems.hex_59.hex_1a.Thm_P2M_FubiniStudyChowHeightFormula__Adr_nil_sup_e5da6bac30f1
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_nil_sup_e5da6bac30f1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:05.112718+00:00
-- url     : https://prove2.me/theorems/591a5182-ad9a-5c92-9b8d-f36a69077a67
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr nil sup e5da6bac30f1: P2 M Fubini Study Chow Height Formula  Adr nil sup e5da6bac30f1
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr nil sup e5da6bac30f1 construction uses the P2 M Fubini Study Chow Height Formula  Adr nil sup e5da6bac30f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L75-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L75-L104

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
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
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}

theorem P2M_FubiniStudyChowHeightFormula__Adr_nil_sup_e5da6bac30f1 (κ : DividedPowers I) (δ : DividedPowers J) (f : R →+* B) (δ' : DividedPowers J')
    (hJ : J' = J ⊔ I.map f) (h₁ : IsDPMorphism δ δ' (RingHom.id B)) (h₂ : IsDPMorphism κ δ' f)
    (hκ : IsNilDP κ) (hδ : IsNilDP δ) : IsNilDP δ' := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«nil_sup» := P2M_FubiniStudyChowHeightFormula__Adr_nil_sup_e5da6bac30f1
