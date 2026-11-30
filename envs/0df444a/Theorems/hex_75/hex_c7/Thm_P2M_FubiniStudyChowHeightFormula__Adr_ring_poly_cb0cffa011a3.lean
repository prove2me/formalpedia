-- Prove2me | Theorems.hex_75.hex_c7.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ring_poly_cb0cffa011a3
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_ring_poly_cb0cffa011a3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:10:46.959043+00:00
-- url     : https://prove2.me/theorems/75c72e60-b556-43db-b405-1f2d14dbdeb2
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr ring poly cb0cffa011a3: P2 M Fubini Study Chow Height Formula  Adr ring poly cb0cffa011a3
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr ring poly cb0cffa011a3 construction uses the P2 M Fubini Study Chow Height Formula  Adr ring poly cb0cffa011a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L83-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L83-L127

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_ring_poly_cb0cffa011a3 (κ : DividedPowers I) (f : R →+* B) (δ : DividedPowers J) (h : ExtDP κ f δ) :
    ∃ (A : Type) (_ : CommRing A) (a : B →+* A) (JA : Ideal A) (θ : DividedPowers JA) (y : A),
      IsDPMorphism δ θ a ∧ ExtDP κ (a.comp f) θ ∧ y ∈ JA ∧
      (∀ (C : Type) [CommRing C] (L : Ideal C) (η : DividedPowers L) (g : B →+* C),
        IsDPMorphism δ η g → ∀ z ∈ L, ∃ G : A →+* C, IsDPMorphism θ η G ∧ G.comp a = g ∧ G y = z) ∧
      ∀ (C : Type) [CommRing C] (G G' : A →+* C), G.comp a = G'.comp a →
        (∀ m, G (θ.dpow m y) = G' (θ.dpow m y)) → G = G' := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«ring_poly» := P2M_FubiniStudyChowHeightFormula__Adr_ring_poly_cb0cffa011a3
