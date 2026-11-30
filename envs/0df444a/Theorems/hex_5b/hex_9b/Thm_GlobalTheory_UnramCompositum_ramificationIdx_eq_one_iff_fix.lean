-- Prove2me | Theorems.hex_5b.hex_9b.Thm_GlobalTheory_UnramCompositum_ramificationIdx_eq_one_iff_fix
-- name    : GlobalTheory.UnramCompositum.ramificationIdx_eq_one_iff_fix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:55.143293+00:00
-- url     : https://prove2.me/theorems/5b9b0dd6-2ccf-449a-ac37-4e91d6ffb936
-- title:
--   Unram Compositum: ramification Idx eq one iff fix
-- statement:
--   The Unram Compositum construction uses the ramification Idx eq one iff fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositumIntermediateFieldExistsPlaceValuationE.lean#L16-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositumIntermediateFieldExistsPlaceValuationE.lean#L16-L44

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositumIntermediateFieldExistsPlaceValuationE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramCompositum

theorem GlobalTheory.UnramCompositum.ramificationIdx_eq_one_iff_fix (k E N : Type) [Field k] [NumberField k] [Field E] [NumberField E]
    [Field N] [NumberField N] [Algebra k E] [Algebra k N] [Algebra E N] [IsScalarTower k E N] [IsGalois k N]
    (Q : Ideal (𝓞 N)) [Q.IsPrime] :
    (Q.under (𝓞 E)).ramificationIdx (𝓞 k) = 1 ↔
      ∀ τ : N ≃ₐ[k] N, (∀ x : 𝓞 N, τ • x - x ∈ Q) → ∀ y : E, τ (algebraMap E N y) = algebraMap E N y := by sorry
