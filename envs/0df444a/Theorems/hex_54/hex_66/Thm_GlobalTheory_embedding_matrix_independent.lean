-- Prove2me | Theorems.hex_54.hex_66.Thm_GlobalTheory_embedding_matrix_independent
-- name    : GlobalTheory.embedding_matrix_independent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:16.957851+00:00
-- url     : https://prove2.me/theorems/5466117f-795c-4463-9185-1ad5b4c7cea0
-- title:
--   Global Theory: embedding matrix independent
-- statement:
--   The Global Theory construction uses the embedding matrix independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingMatrixIndependent.lean#L9-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingMatrixIndependent.lean#L9-L77

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_66.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingMatrixIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory

theorem GlobalTheory.embedding_matrix_independent : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ_[p] Λ) (c : Fin d → C), (∀ σ : Λ →+* O, ∑ j, c j * algebraMap O C (σ (b j)) = 0) → c = 0 := by sorry
