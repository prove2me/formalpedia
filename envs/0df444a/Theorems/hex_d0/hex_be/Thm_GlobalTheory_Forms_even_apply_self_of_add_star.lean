-- Prove2me | Theorems.hex_d0.hex_be.Thm_GlobalTheory_Forms_even_apply_self_of_add_star
-- name    : GlobalTheory.Forms.even_apply_self_of_add_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:20.314889+00:00
-- url     : https://prove2.me/theorems/d0befd9f-d498-5f7d-a6ff-9aa3df122cbc
-- title:
--   Forms: even apply self of add star
-- statement:
--   The Forms construction uses the even apply self of add star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L456-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L456-L458

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]

theorem GlobalTheory.Forms.even_apply_self_of_add_star {b : Bil Y ℤ} (hb : b ∈ balForms ℤ O Y ℤ) {w : O}
    (hw : w + star w = 1) (y : Y) : Even (b y y) := by sorry
