-- Prove2me | Theorems.hex_7e.hex_61.Thm_P2M_GlobalTheory_T_exists_ne_zero_forall_complexPoint_separate__717d0af5e952
-- name    : P2M_GlobalTheory_T_exists_ne_zero_forall_complexPoint_separate__717d0af5e952
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:05:04.079693+00:00
-- url     : https://prove2.me/theorems/7e61c531-1976-5f92-a5ed-c386124868ec
-- title:
--   P2 M Global Theory T exists ne zero forall complex Point separate  717d0af5e952: P2 M Global Theory T exists ne zero forall complex Point separate  717d0af5e952
-- statement:
--   The P2 M Global Theory T exists ne zero forall complex Point separate  717d0af5e952 construction uses the P2 M Global Theory T exists ne zero forall complex Point separate  717d0af5e952 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroForallComplexPointSeparateStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroForallComplexPointSeparateStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointSeparate
import Mathlib
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_3f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointSeparateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_ne_zero_forall_complexPoint_separate__717d0af5e952 : ∀ (B A F : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [Field F] (j₁ j₂ : A →+* F), j₁.comp (algebraMap B A) = j₂.comp (algebraMap B A) → Function.Injective (j₁.comp (algebraMap B A)) → ∀ a : A, j₁ a ≠ j₂ a → ∃ q : B, q ≠ 0 ∧ ∀ φ : B →+* ℂ, φ q ≠ 0 → ∃ y₁ y₂ : A →+* ℂ, y₁.comp (algebraMap B A) = φ ∧ y₂.comp (algebraMap B A) = φ ∧ y₁ a ≠ y₂ a := by sorry

alias «GlobalTheory».«T».«exists_ne_zero_forall_complexPoint_separate'» := P2M_GlobalTheory_T_exists_ne_zero_forall_complexPoint_separate__717d0af5e952
