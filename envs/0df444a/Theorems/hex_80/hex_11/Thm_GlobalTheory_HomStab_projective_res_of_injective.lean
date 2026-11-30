-- Prove2me | Theorems.hex_80.hex_11.Thm_GlobalTheory_HomStab_projective_res_of_injective
-- name    : GlobalTheory.HomStab.projective_res_of_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:11.194151+00:00
-- url     : https://prove2.me/theorems/8011f67f-87bf-55b9-84ad-ebebb112e549
-- title:
--   Hom Stab: projective res of injective
-- statement:
--   The Hom Stab construction uses the projective res of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ProjectiveResFreeRepOfInjective.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ProjectiveResFreeRepOfInjective.lean#L19-L29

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

theorem GlobalTheory.HomStab.projective_res_of_injective {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : H →* G) (hφ : Function.Injective φ) (P : Rep k G) [Projective P] :
    Projective (Rep.res φ P) := by sorry
