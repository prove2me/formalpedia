-- Prove2me | Theorems.hex_84.hex_c4.Thm_P2M_GlobalTheory_PlaneNormReduce_hE_swap__036a850ca6ef
-- name    : P2M_GlobalTheory_PlaneNormReduce_hE_swap__036a850ca6ef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:01.968575+00:00
-- url     : https://prove2.me/theorems/84c475dc-1f24-593c-9a00-120b5f8efc0f
-- title:
--   P2 M Global Theory Plane Norm Reduce h E swap  036a850ca6ef: P2 M Global Theory Plane Norm Reduce h E swap  036a850ca6ef
-- statement:
--   The P2 M Global Theory Plane Norm Reduce h E swap  036a850ca6ef construction uses the P2 M Global Theory Plane Norm Reduce h E swap  036a850ca6ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean#L35-L41

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_9e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetPlaneReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaneNormReduce
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_PlaneNormReduce_hE_swap__036a850ca6ef (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J) (x y : Fin M → E) : hE σ J y x = σ (hE σ J x y) := by sorry

alias «GlobalTheory».«PlaneNormReduce».«hE_swap'» := P2M_GlobalTheory_PlaneNormReduce_hE_swap__036a850ca6ef
