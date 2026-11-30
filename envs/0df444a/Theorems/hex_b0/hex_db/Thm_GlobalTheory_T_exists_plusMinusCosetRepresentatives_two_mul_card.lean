-- Prove2me | Theorems.hex_b0.hex_db.Thm_GlobalTheory_T_exists_plusMinusCosetRepresentatives_two_mul_card
-- name    : GlobalTheory.T.exists_plusMinusCosetRepresentatives_two_mul_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:47:54.796298+00:00
-- url     : https://prove2.me/theorems/b0db0c23-b2e6-4090-a3f7-8d4bd2000528
-- title:
--   T: exists plus Minus Coset Representatives two mul card
-- statement:
--   The T construction uses the exists plus Minus Coset Representatives two mul card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlusMinusCosetRepresentativesTwoMulCardStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlusMinusCosetRepresentativesTwoMulCardStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCard
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_07.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_plusMinusCosetRepresentatives_two_mul_card : ∀ (Γ : Subgroup SL(2, ℤ)), Γ.FiniteIndex → (-1 : SL(2, ℤ)) ∉ Γ → ∃ (r : ℕ) (s : Fin r → SL(2, ℤ)), IsReps Γ s ∧ 2 * r = Γ.index := by sorry
