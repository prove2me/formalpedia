-- Prove2me | Theorems.hex_5d.hex_0a.Thm_GlobalTheory_homStab_step
-- name    : GlobalTheory.homStab_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:31:05.368965+00:00
-- url     : https://prove2.me/theorems/5d0af0cc-2507-5655-8aa5-fa552da8b52e
-- title:
--   Global Theory: hom Stab step
-- statement:
--   The Global Theory construction uses the hom Stab step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/QuillenStaircaseStepSurjective.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/QuillenStaircaseStepSurjective.lean#L8-L33

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_0e.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_QuillenStaircaseStepSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory

theorem GlobalTheory.homStab_step : ∀ (k G : Type) [CommRing k] [Group G] (C₃ C₂ Z₁ C₁ Z₀ : Rep k G) (a : C₃ ⟶ C₂)
    (b : C₂ ⟶ Z₁) (ι : Z₁ ⟶ C₁) (e : C₁ ⟶ Z₀) (h : ι ≫ e = 0), (ShortComplex.mk ι e h).ShortExact →
    a ≫ b = 0 → ∀ q : ℕ, Function.Surjective (hMap b q).hom →
    Function.Exact (hMap a q).hom (hMap (b ≫ ι) q).hom → Function.Surjective (hMap e (q + 1)).hom := by sorry
