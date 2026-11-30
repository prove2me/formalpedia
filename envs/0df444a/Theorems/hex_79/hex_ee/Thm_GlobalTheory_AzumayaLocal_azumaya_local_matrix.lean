-- Prove2me | Theorems.hex_79.hex_ee.Thm_GlobalTheory_AzumayaLocal_azumaya_local_matrix
-- name    : GlobalTheory.AzumayaLocal.azumaya_local_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:04.801819+00:00
-- url     : https://prove2.me/theorems/79ee38dd-4085-4bec-8f29-0f46934c7fc8
-- title:
--   Azumaya Local: azumaya local matrix
-- statement:
--   The Azumaya Local construction uses the azumaya local matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaFreeRankSqEquivMatrixOverLocal.lean#L76-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaFreeRankSqEquivMatrixOverLocal.lean#L76-L106

import Mathlib
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_76.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotentStatement
import Definitions.hex_bc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebraStatement
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotentStatement
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.AzumayaLocal

theorem GlobalTheory.AzumayaLocal.azumaya_local_matrix : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
