-- Prove2me | Theorems.hex_c2.hex_52.Thm_GlobalTheory_T_leviWhittakerColumnCharacter_eigen_vecMul_ne_bot
-- name    : GlobalTheory.T.leviWhittakerColumnCharacter_eigen_vecMul_ne_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:42:55.92856+00:00
-- url     : https://prove2.me/theorems/c252286f-d9a4-55fa-a6f5-e32e0b4b8d6f
-- title:
--   T: levi Whittaker Column Character eigen vec Mul ne bot
-- statement:
--   The T construction uses the levi Whittaker Column Character eigen vec Mul ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerColumnCharacterEigenVecMulNeBotStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerColumnCharacterEigenVecMulNeBotStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBot
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.leviWhittakerColumnCharacter_eigen_vecMul_ne_bot : ∀ (F : Type) [Field F] (ψ : AddChar F ℂ) (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) (k : Fin r) (l : Fin r → F) (h : blockTri (κ := F) b), (∀ i j, ((h : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j ≠ (1 : Matrix (Fin r) (Fin r) F) i j → i < k ∧ j < k) → eig σ (colSet F b k.val) (colChar ψ b k l) ≠ ⊥ → eig σ (colSet F b k.val) (colChar ψ b k (Matrix.vecMul l ((h : GL (Fin r) F) : Matrix (Fin r) (Fin r) F))) ≠ ⊥ := by sorry
