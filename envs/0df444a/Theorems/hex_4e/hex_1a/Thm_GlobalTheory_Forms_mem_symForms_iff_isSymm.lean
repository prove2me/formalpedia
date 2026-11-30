-- Prove2me | Theorems.hex_4e.hex_1a.Thm_GlobalTheory_Forms_mem_symForms_iff_isSymm
-- name    : GlobalTheory.Forms.mem_symForms_iff_isSymm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:29:48.731137+00:00
-- url     : https://prove2.me/theorems/4e1ab84e-8cf3-54f4-b91f-c12484b812a7
-- title:
--   Forms: mem sym Forms iff is Symm
-- statement:
--   The Forms construction uses the mem sym Forms iff is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L31-L33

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
variable (S : Type*) [Semiring S] (Y : Type*) [AddCommGroup Y] (A : Type*) [AddCommGroup A]
  [Module S A]
variable {S Y A}

theorem GlobalTheory.Forms.mem_symForms_iff_isSymm {b : Bil Y ℤ} :
    b ∈ symForms ℤ Y ℤ ↔ LinearMap.BilinForm.IsSymm b := by sorry
