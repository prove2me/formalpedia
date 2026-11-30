-- Prove2me | Theorems.hex_5d.hex_0a.Thm_GlobalTheory_Forms_dualMap_balInclusion_surjective
-- name    : GlobalTheory.Forms.dualMap_balInclusion_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:16.548384+00:00
-- url     : https://prove2.me/theorems/5d0ab5e2-b539-5247-b0a0-debea7b2c7b5
-- title:
--   Forms: dual Map bal Inclusion surjective
-- statement:
--   The Forms construction uses the dual Map bal Inclusion surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L700-L705
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L700-L705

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
variable (O Y)

theorem GlobalTheory.Forms.dualMap_balInclusion_surjective [Module.Finite ℤ Y] [Module.Free ℤ Y] :
    Function.Surjective (balInclusion O Y).dualMap := by sorry
