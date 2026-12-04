-- Prove2me | Theorems.hex_90.hex_17.Thm_GlobalTheory_ThetaFacCompl_exists_of_mem_span_image
-- name    : GlobalTheory.ThetaFacCompl.exists_of_mem_span_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:14.850149+00:00
-- url     : https://prove2.me/theorems/90175a3d-3f1c-59da-a83a-0372c2fc2be3
-- title:
--   Theta Fac Compl: exists of mem span image
-- statement:
--   The Theta Fac Compl construction uses the exists of mem span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L96-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L96-L111

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (Z : Submodule ℂ M) (q : M → M → ℂ)

theorem GlobalTheory.ThetaFacCompl.exists_of_mem_span_image {N : Type*} [AddCommGroup N] [Module ℂ N] (D A : Submodule ℂ M) (T : M → N)
    (hT : ∀ x ∈ D, ∀ y ∈ D, ∀ c : ℂ, T (x + c • y) = T x + c • T y) (hA : A ≤ D) {f : N}
    (hf : f ∈ Submodule.span ℂ (T '' (A : Set M))) : ∃ w ∈ A, T w = f := by sorry
