-- Prove2me | Theorems.hex_71.hex_03.Thm_GlobalTheory_T_exists_mixedSpace_dual_vector_traceForm
-- name    : GlobalTheory.T.exists_mixedSpace_dual_vector_traceForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:06:21.3579+00:00
-- url     : https://prove2.me/theorems/71034e5f-7b84-5af9-8915-92fac62b4164
-- title:
--   T: exists mixed Space dual vector trace Form
-- statement:
--   The T construction uses the exists mixed Space dual vector trace Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedSpaceDualVectorTraceFormStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedSpaceDualVectorTraceFormStatement.lean#L11-L15

import Mathlib
import Definitions.hex_e1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedSpaceDualVectorTraceForm
import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_de.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedSpaceDualVectorTraceFormStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mixedSpace_dual_vector_traceForm : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ℓ : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℝ),
    (∀ z : mixedEmbedding.mixedSpace F, z ≠ 0 → ∃ u, ℓ (z * u) ≠ 0) →
    ∀ lam : (κ → mixedEmbedding.mixedSpace F) →ₗ[ℝ] ℝ, ∃ u : κ → mixedEmbedding.mixedSpace F,
      ∀ x, ℓ (∑ k, x k * u k) = lam x := by sorry
