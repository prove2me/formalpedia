-- Prove2me | Theorems.hex_80.hex_e4.Thm_GlobalTheory_Forms_mem_range_pullback_iff
-- name    : GlobalTheory.Forms.mem_range_pullback_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:29:41.395549+00:00
-- url     : https://prove2.me/theorems/80e422bc-2960-51ce-af4e-c8ab5dcaa289
-- title:
--   Forms: mem range pullback iff
-- statement:
--   The Forms construction uses the mem range pullback iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L85-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L85-L114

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

theorem GlobalTheory.Forms.mem_range_pullback_iff {f : Y →ₗ[ℤ] Y'} (hf : Function.Surjective f) {b : Bil Y A}
    (hb : b ∈ symForms S Y A) :
    b ∈ LinearMap.range (pullback S A f) ↔ LinearMap.ker f ≤ LinearMap.ker b := by sorry
