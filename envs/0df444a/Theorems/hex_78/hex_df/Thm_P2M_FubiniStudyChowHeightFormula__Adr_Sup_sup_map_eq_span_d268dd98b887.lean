-- Prove2me | Theorems.hex_78.hex_df.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_sup_map_eq_span_d268dd98b887
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Sup_sup_map_eq_span_d268dd98b887
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:04:29.191656+00:00
-- url     : https://prove2.me/theorems/78df960d-0040-5959-8632-49784f45ff08
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Sup sup map eq span d268dd98b887: P2 M Fubini Study Chow Height Formula  Adr Sup sup map eq span d268dd98b887
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Sup sup map eq span d268dd98b887 construction uses the P2 M Fubini Study Chow Height Formula  Adr Sup sup map eq span d268dd98b887 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L72-L73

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Sup_sup_map_eq_span_d268dd98b887 (f : R →+* B) : J ⊔ I.map f = Ideal.span ((J : Set B) ∪ f '' I) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Sup».«sup_map_eq_span» := P2M_FubiniStudyChowHeightFormula__Adr_Sup_sup_map_eq_span_d268dd98b887
