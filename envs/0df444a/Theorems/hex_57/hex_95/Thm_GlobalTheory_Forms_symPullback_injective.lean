-- Prove2me | Theorems.hex_57.hex_95.Thm_GlobalTheory_Forms_symPullback_injective
-- name    : GlobalTheory.Forms.symPullback_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:29:32.306249+00:00
-- url     : https://prove2.me/theorems/57952cdb-5948-5608-bd8b-c0df5b1ff5e6
-- title:
--   Forms: sym Pullback injective
-- statement:
--   The Forms construction uses the sym Pullback injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L124-L126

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
variable (S : Type*) [Semiring S] {Y Y' Y'' : Type*} [AddCommGroup Y] [AddCommGroup Y']
  [AddCommGroup Y''] (A : Type*) [AddCommGroup A] [Module S A]
variable {S A}

theorem GlobalTheory.Forms.symPullback_injective {f : Y →ₗ[ℤ] Y'} (hf : Function.Surjective f) :
    Function.Injective (symPullback S A f) := by sorry
