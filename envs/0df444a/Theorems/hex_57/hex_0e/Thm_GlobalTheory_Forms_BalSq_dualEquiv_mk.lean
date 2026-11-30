-- Prove2me | Theorems.hex_57.hex_0e.Thm_GlobalTheory_Forms_BalSq_dualEquiv_mk
-- name    : GlobalTheory.Forms.BalSq.dualEquiv_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:55.546034+00:00
-- url     : https://prove2.me/theorems/570e85cf-b3bb-51e9-9e49-7d5c589fb228
-- title:
--   Bal Sq: dual Equiv mk
-- statement:
--   The Bal Sq construction uses the dual Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L690-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L690-L691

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
open GlobalTheory.Forms.BalSq

theorem GlobalTheory.Forms.BalSq.dualEquiv_mk [Module.Finite ℤ Y] (y y' : Y) (b : BalLattice O Y) :
    dualEquiv O Y (mk O y y') b = (b : Bil Y ℤ) y y' := by sorry
