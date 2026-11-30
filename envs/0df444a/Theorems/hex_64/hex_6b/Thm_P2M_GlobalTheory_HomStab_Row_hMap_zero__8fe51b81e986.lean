-- Prove2me | Theorems.hex_64.hex_6b.Thm_P2M_GlobalTheory_HomStab_Row_hMap_zero__8fe51b81e986
-- name    : P2M_GlobalTheory_HomStab_Row_hMap_zero__8fe51b81e986
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:31:03.747134+00:00
-- url     : https://prove2.me/theorems/646b472e-2444-5f0c-ae58-cc1fcf784824
-- title:
--   P2 M Global Theory Hom Stab Row h Map zero  8fe51b81e986: P2 M Global Theory Hom Stab Row h Map zero  8fe51b81e986
-- statement:
--   The P2 M Global Theory Hom Stab Row h Map zero  8fe51b81e986 construction uses the P2 M Global Theory Hom Stab Row h Map zero  8fe51b81e986 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/HomologyRowExactOfStabilisationPattern.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/HomologyRowExactOfStabilisationPattern.lean#L8-L11

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_05.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_HomologyRowExactOfStabilisationPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.Row

theorem P2M_GlobalTheory_HomStab_Row_hMap_zero__8fe51b81e986 {k G : Type} [CommRing k] [Group G] (A B : Rep k G) (n : ℕ) :
    hMap (0 : A ⟶ B) n = 0 := by sorry

alias «GlobalTheory».«HomStab».«Row».«hMap_zero'» := P2M_GlobalTheory_HomStab_Row_hMap_zero__8fe51b81e986
