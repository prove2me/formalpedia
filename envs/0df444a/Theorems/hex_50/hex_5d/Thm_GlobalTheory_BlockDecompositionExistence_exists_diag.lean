-- Prove2me | Theorems.hex_50.hex_5d.Thm_GlobalTheory_BlockDecompositionExistence_exists_diag
-- name    : GlobalTheory.BlockDecompositionExistence.exists_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:43:42.30369+00:00
-- url     : https://prove2.me/theorems/505dbef2-f79b-4f2f-8ee9-54009998d180
-- title:
--   Block Decomposition Existence: exists diag
-- statement:
--   The Block Decomposition Existence construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean#L215-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean#L215-L242

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
import Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockDecompositionExistence
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.BlockDecompositionExistence.exists_diag (b : Fin r → ℕ) {ι : Type} [Fintype ι] {n : ι → ℕ} (E : (Σ c, Fin (n c)) ≃ Fin r)
    (hE : ∀ x y, b (E x) = b (E y) ↔ x.1 = y.1) :
    ∃ D : (∀ c, GL (Fin (n c)) F) →* blockTri (κ := F) b,
      (∀ x c i j, ((D x : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) (E ⟨c, i⟩) (E ⟨c, j⟩) =
        (x c : Matrix (Fin (n c)) (Fin (n c)) F) i j) ∧
      ∀ x c c' i j, c ≠ c' → ((D x : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) (E ⟨c, i⟩) (E ⟨c', j⟩) = 0 := by sorry
