-- Prove2me | Theorems.hex_6c.hex_b8.Thm_GlobalTheory_LocMatrix_locOrder_matrix
-- name    : GlobalTheory.LocMatrix.locOrder_matrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:58:26.931922+00:00
-- url     : https://prove2.me/theorems/6cb82547-1ec7-5d20-8ee5-63c49bbc61b4
-- title:
--   Loc Matrix: loc Order matrix
-- statement:
--   The Loc Matrix construction uses the loc Order matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinLocalOrderTensorPadicMatrixAlmostAll.lean#L27-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinLocalOrderTensorPadicMatrixAlmostAll.lean#L27-L57

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionAvoidPrime
import Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenOrderFinite
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderContainingIntegers
import Definitions.hex_be.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicFreeAlmostAllStatement
import Definitions.hex_7b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAllStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocalStatement
import Definitions.hex_5c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement
import Definitions.hex_7f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.LocMatrix

theorem GlobalTheory.LocMatrix.locOrder_matrix : ∀ (F B : Type) [Field F] [NumberField F] [Ring B] [Algebra F B] [Algebra ℚ B]
    [IsScalarTower ℚ F B] [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B] (n : ℕ),
    Module.finrank F B = n ^ 2 → ∀ (OB : Subring B), Module.Finite ℤ OB →
    (∀ b : B, ∃ m : ℕ, 0 < m ∧ (m : B) * b ∈ OB) →
    ∃ N : ℕ, 0 < N ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N →
      ∃ ψ : locOrder ℓ OB ≃ₐ[ℤ_[ℓ]] Matrix (Fin n) (Fin n) (cenOrder ℓ F), CentreCompat ℓ OB ψ := by sorry
