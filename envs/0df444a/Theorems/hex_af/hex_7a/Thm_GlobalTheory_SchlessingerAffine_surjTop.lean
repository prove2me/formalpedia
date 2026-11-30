-- Prove2me | Theorems.hex_af.hex_7a.Thm_GlobalTheory_SchlessingerAffine_surjTop
-- name    : GlobalTheory.SchlessingerAffine.surjTop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:16.306527+00:00
-- url     : https://prove2.me/theorems/af7abcae-c86b-586c-bdb0-6d646018c03b
-- title:
--   Schlessinger Affine: surj Top
-- statement:
--   The Schlessinger Affine construction uses the surj Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutAffineFlatAndPushouts.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutAffineFlatAndPushouts.lean#L41-L46

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProductStatement
import Definitions.hex_d9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutAffineFlatAndPushouts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.SchlessingerAffine

theorem GlobalTheory.SchlessingerAffine.surjTop {R S : CommRingCat.{0}} (f : R ⟶ S) (h : Function.Surjective f) :
    Function.Surjective (Spec.map f).appTop := by sorry
