-- Prove2me | Theorems.hex_93.hex_c0.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ring_adj_d75af9f762d6
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_ring_adj_d75af9f762d6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:05.886102+00:00
-- url     : https://prove2.me/theorems/93c03f12-f5c5-5f6f-89ca-56b2cbfd3cc6
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr ring adj d75af9f762d6: P2 M Fubini Study Chow Height Formula  Adr ring adj d75af9f762d6
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr ring adj d75af9f762d6 construction uses the P2 M Fubini Study Chow Height Formula  Adr ring adj d75af9f762d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L129-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L129-L160

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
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
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}

theorem P2M_FubiniStudyChowHeightFormula__Adr_ring_adj_d75af9f762d6 (κ : DividedPowers I) (f : R →+* B) (δ : DividedPowers J) (h : ExtDP κ f δ) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ (A : Type) (_ : CommRing A) (a : B →+* A) (JA : Ideal A) (θ : DividedPowers JA) (y : A),
      IsDPMorphism δ θ a ∧ IsLev θ n ∧ ExtDP κ (a.comp f) θ ∧ y ∈ JA ∧
      ∀ (C : Type) [CommRing C] (L : Ideal C) (η : DividedPowers L), IsLev η n → ∀ g : B →+* C,
        IsDPMorphism δ η g → ∀ z ∈ L, ∃! G : A →+* C, IsDPMorphism θ η G ∧ G.comp a = g ∧ G y = z := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«ring_adj» := P2M_FubiniStudyChowHeightFormula__Adr_ring_adj_d75af9f762d6
