-- Prove2me | Theorems.hex_a7.hex_fe.Thm_GlobalTheory_BlockDecompositionExistence_exists_proj
-- name    : GlobalTheory.BlockDecompositionExistence.exists_proj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:13.316878+00:00
-- url     : https://prove2.me/theorems/a7fe47c8-34ec-5df9-a909-8969c61cd543
-- title:
--   Block Decomposition Existence: exists proj
-- statement:
--   The Block Decomposition Existence construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean#L244-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean#L244-L269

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

theorem GlobalTheory.BlockDecompositionExistence.exists_proj (b : Fin r → ℕ) {ι : Type} {n : ι → ℕ} (E : (Σ c, Fin (n c)) ≃ Fin r)
    (hE : ∀ x y, b (E x) = b (E y) ↔ x.1 = y.1) :
    ∃ B : blockTri (κ := F) b →* (∀ c, GL (Fin (n c)) F),
      ∀ p c i j, (B p c : Matrix (Fin (n c)) (Fin (n c)) F) i j =
        ((p : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) (E ⟨c, i⟩) (E ⟨c, j⟩) := by sorry
