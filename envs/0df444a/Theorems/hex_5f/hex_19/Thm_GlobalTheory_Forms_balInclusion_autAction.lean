-- Prove2me | Theorems.hex_5f.hex_19.Thm_GlobalTheory_Forms_balInclusion_autAction
-- name    : GlobalTheory.Forms.balInclusion_autAction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:37:38.027079+00:00
-- url     : https://prove2.me/theorems/5f199506-f6cf-5b7f-8119-b1df8950e35e
-- title:
--   Forms: bal Inclusion aut Action
-- statement:
--   The Forms construction uses the bal Inclusion aut Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L614-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L614-L616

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

theorem GlobalTheory.Forms.balInclusion_autAction (g : Y ≃ₗ[O] Y) (b : BalLattice O Y) :
    balInclusion O Y (autAction ℤ O Y ℤ g b) =
      symAction ℤ Y ℤ (autToGL O Y g) (balInclusion O Y b) := by sorry
