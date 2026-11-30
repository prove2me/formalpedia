-- Prove2me | Theorems.hex_ab.hex_41.Thm_GlobalTheory_Forms_IsBalanced_add_of_add_star
-- name    : GlobalTheory.Forms.IsBalanced.add_of_add_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:37:46.070271+00:00
-- url     : https://prove2.me/theorems/ab4109c8-0808-5024-9cd6-bce9cb5f336c
-- title:
--   Is Balanced: add of add star
-- statement:
--   The Is Balanced construction uses the add of add star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L408-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L408-L410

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

theorem GlobalTheory.Forms.IsBalanced.add_of_add_star {b : Bil Y A} (hb : IsBalanced O b) {w : O}
    (hw : w + star w = 1) (y y' : Y) : b y (w • y') + b (w • y) y' = b y y' := by sorry
