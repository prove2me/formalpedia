-- Prove2me | Theorems.hex_d7.hex_d4.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_split__c723de189b5f
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_dp_split__c723de189b5f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:10.028125+00:00
-- url     : https://prove2.me/theorems/d7d4c4eb-b00b-5db8-a489-fdb231a35ebf
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr dp split  c723de189b5f: P2 M Fubini Study Chow Height Formula  Adr dp split  c723de189b5f
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr dp split  c723de189b5f construction uses the P2 M Fubini Study Chow Height Formula  Adr dp split  c723de189b5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpSplit.lean#L67-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpSplit.lean#L67-L254

import Mathlib
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
import Definitions.hex_b3.hex_e6.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpSplit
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

theorem P2M_FubiniStudyChowHeightFormula__Adr_dp_split__c723de189b5f : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (P : Type) [CommRing P] [Algebra B P] (ε : P →ₐ[B] B) (𝔞 : Ideal P) (η : DividedPowers 𝔞), (∀ p, p ∈ 𝔞 ↔ ε p = 0) → ∃ θ : DividedPowers (J.map (algebraMap B P) ⊔ 𝔞), IsDPMorphism δ θ (algebraMap B P) ∧ ∀ n, ∀ p ∈ 𝔞, θ.dpow n p = η.dpow n p := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«dp_split'» := P2M_FubiniStudyChowHeightFormula__Adr_dp_split__c723de189b5f
