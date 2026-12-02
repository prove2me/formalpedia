-- Prove2me | Theorems.hex_4b.hex_69.Thm_GlobalTheory_T_dvr_embedding_ring_hom_property
-- name    : GlobalTheory.T.dvr_embedding_ring_hom_property
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:54.77344+00:00
-- url     : https://prove2.me/theorems/4b6942be-2b24-4f4f-92b0-0a6cbf4d4760
-- title:
--   T: dvr embedding ring hom property
-- statement:
--   The T construction uses the dvr embedding ring hom property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrEmbeddingRingHomPropertyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrEmbeddingRingHomPropertyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_45.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingRingHomProperty
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_e7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingRingHomPropertyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dvr_embedding_ring_hom_property : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ τ : Λ →+* O, ∃ s : RL p O Λ, (∀ f, IsTheta τ f → f s ≠ 0) ∧ (∀ σ f, σ ≠ τ → IsTheta σ f → f s = 0) ∧ ∀ f, IsTheta τ f → ∀ r, f r = 0 → (inA (xi ε) : RL p O Λ) ∣ s * r := by sorry
