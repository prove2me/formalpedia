-- Prove2me | Theorems.hex_75.hex_c2.Thm_GlobalTheory_T_exists_order_containing_integers
-- name    : GlobalTheory.T.exists_order_containing_integers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:35.108744+00:00
-- url     : https://prove2.me/theorems/75c20719-e16f-4377-b6db-03786d07037b
-- title:
--   T: exists order containing integers
-- statement:
--   The T construction uses the exists order containing integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderContainingIntegers.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderContainingIntegers.lean#L6-L11

import Mathlib
import Definitions.hex_11.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTChartExistsHolds
import Mathlib
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderContainingIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_order_containing_integers : ∀ (F B : Type) [Field F] [NumberField F] [Ring B] [Algebra F B] [Algebra ℚ B]
    [IsScalarTower ℚ F B] (OB : Subring B), Module.Finite ℤ OB →
    (∀ b : B, ∃ m : ℕ, 0 < m ∧ (m : B) * b ∈ OB) →
    ∃ Λ : Subring B, OB ≤ Λ ∧ (∀ a : NumberField.RingOfIntegers F, algebraMap F B (a : F) ∈ Λ) ∧
      Module.Finite ℤ Λ ∧ ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Λ, (N : B) * x ∈ OB := by sorry
