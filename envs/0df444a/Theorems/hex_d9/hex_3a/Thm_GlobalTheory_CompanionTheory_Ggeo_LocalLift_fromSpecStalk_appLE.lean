-- Prove2me | Theorems.hex_d9.hex_3a.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_fromSpecStalk_appLE
-- name    : GlobalTheory.CompanionTheory.Ggeo.LocalLift.fromSpecStalk_appLE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:00:09.885264+00:00
-- url     : https://prove2.me/theorems/d93ab49a-6334-4eaf-8bdd-aa629b20f7c8
-- title:
--   Local Lift: from Spec Stalk app LE
-- statement:
--   The Local Lift construction uses the from Spec Stalk app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L55-L68

import Mathlib
import Definitions.hex_27.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.LocalLift

theorem GlobalTheory.CompanionTheory.Ggeo.LocalLift.fromSpecStalk_appLE {X : Scheme.{0}} {U : X.Opens} {p : X} (hp : p ∈ U)
    (h : (⊤ : (Spec (X.presheaf.stalk p)).Opens) ≤ X.fromSpecStalk p ⁻¹ᵁ U) :
    (X.fromSpecStalk p).appLE U ⊤ h =
      X.presheaf.germ U p hp ≫ (Scheme.ΓSpecIso (X.presheaf.stalk p)).inv := by sorry
