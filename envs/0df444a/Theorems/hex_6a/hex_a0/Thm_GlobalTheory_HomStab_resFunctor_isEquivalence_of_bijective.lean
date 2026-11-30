-- Prove2me | Theorems.hex_6a.hex_a0.Thm_GlobalTheory_HomStab_resFunctor_isEquivalence_of_bijective
-- name    : GlobalTheory.HomStab.resFunctor_isEquivalence_of_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:12.619289+00:00
-- url     : https://prove2.me/theorems/6aa0bb7a-e931-52f1-82cb-285dbb4b4c12
-- title:
--   Hom Stab: res Functor is Equivalence of bijective
-- statement:
--   The Hom Stab construction uses the res Functor is Equivalence of bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ProjectiveResFreeRepOfInjective.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ProjectiveResFreeRepOfInjective.lean#L7-L17

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_3c.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ProjectiveResFreeRepOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab

theorem GlobalTheory.HomStab.resFunctor_isEquivalence_of_bijective {k G H : Type} [CommRing k] [Group G] [Group H]
    (ψ : H →* G) (hψ : Function.Bijective ψ) : (Rep.resFunctor (k := k) ψ).IsEquivalence := by sorry
