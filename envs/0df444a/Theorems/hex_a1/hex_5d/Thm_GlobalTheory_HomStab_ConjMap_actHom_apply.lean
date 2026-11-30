-- Prove2me | Theorems.hex_a1.hex_5d.Thm_GlobalTheory_HomStab_ConjMap_actHom_apply
-- name    : GlobalTheory.HomStab.ConjMap.actHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:59:09.639562+00:00
-- url     : https://prove2.me/theorems/a15d8d66-a357-5040-8cdd-857dcc31b86b
-- title:
--   Conj Map: act Hom apply
-- statement:
--   The Conj Map construction uses the act Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GroupHomologyMapEqOfInnerConj.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GroupHomologyMapEqOfInnerConj.lean#L13-L14

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_8f.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_InnerAutActsTriviallyGroupHomology
import Definitions.hex_31.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyMapEqOfInnerConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.ConjMap

theorem GlobalTheory.HomStab.ConjMap.actHom_apply {k G : Type} [CommRing k] [Group G] (B : Rep k G) (g : G) (x : B) :
    (actHom B g).hom x = B.ρ g x := by sorry
