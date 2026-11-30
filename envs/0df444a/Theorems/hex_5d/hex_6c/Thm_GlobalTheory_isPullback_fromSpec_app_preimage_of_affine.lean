-- Prove2me | Theorems.hex_5d.hex_6c.Thm_GlobalTheory_isPullback_fromSpec_app_preimage_of_affine
-- name    : GlobalTheory.isPullback_fromSpec_app_preimage_of_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:56.033623+00:00
-- url     : https://prove2.me/theorems/5d6cb73e-f53a-49ca-a001-3865062c6162
-- title:
--   Global Theory: is Pullback from Spec app preimage of affine
-- statement:
--   The Global Theory construction uses the is Pullback from Spec app preimage of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsFiniteFlatRankOfFiniteFlat.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsFiniteFlatRankOfFiniteFlat.lean#L6-L10

import Mathlib
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory

theorem GlobalTheory.isPullback_fromSpec_app_preimage_of_affine {X T : Scheme.{0}} (p : X ⟶ T) {U : T.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    IsPullback hV.fromSpec (Spec.map (p.app U)) p hU.fromSpec := by sorry
