-- Prove2me | Theorems.hex_81.hex_2e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_of_std_79380e42548e
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_dp_of_std_79380e42548e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:04.995518+00:00
-- url     : https://prove2.me/theorems/812e329b-3457-5817-8af1-ed16149e8e5b
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr dp of std 79380e42548e: P2 M Fubini Study Chow Height Formula  Adr dp of std 79380e42548e
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr dp of std 79380e42548e construction uses the P2 M Fubini Study Chow Height Formula  Adr dp of std 79380e42548e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/RingTrunc.lean#L24-L42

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_dp_of_std_79380e42548e (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J)) (hQ : Q.IsStd δ η)
    {C : Type} [CommRing C] {L : Ideal C} (θ : DividedPowers L) (F : Q.P →+* C) (c : C) (hc : c ∈ L)
    (hF : IsDPMorphism δ θ (F.comp (algebraMap B Q.P))) (he : ∀ n, F (Q.e n) = θ.dpow n c) :
    IsDPMorphism η θ F := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«dp_of_std» := P2M_FubiniStudyChowHeightFormula__Adr_dp_of_std_79380e42548e
