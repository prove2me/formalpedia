-- Prove2me | Theorems.hex_9d.hex_ff.Thm_GlobalTheory_Forms_pullback_mem_symForms_iff
-- name    : GlobalTheory.Forms.pullback_mem_symForms_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:32:20.964057+00:00
-- url     : https://prove2.me/theorems/9dffd49a-fc58-58fe-afdd-c5f760c2f73a
-- title:
--   Forms: pullback mem sym Forms iff
-- statement:
--   The Forms construction uses the pullback mem sym Forms iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L78-L83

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

theorem GlobalTheory.Forms.pullback_mem_symForms_iff {f : Y →ₗ[ℤ] Y'} (hf : Function.Surjective f) {b : Bil Y' A} :
    pullback S A f b ∈ symForms S Y A ↔ b ∈ symForms S Y' A := by sorry
