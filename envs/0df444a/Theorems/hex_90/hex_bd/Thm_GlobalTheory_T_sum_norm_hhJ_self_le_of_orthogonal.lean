-- Prove2me | Theorems.hex_90.hex_bd.Thm_GlobalTheory_T_sum_norm_hhJ_self_le_of_orthogonal
-- name    : GlobalTheory.T.sum_norm_hhJ_self_le_of_orthogonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T04:35:37.08367+00:00
-- url     : https://prove2.me/theorems/90bd1b5c-2f70-4305-a547-478dc647fbb1
-- title:
--   T: sum norm hh J self le of orthogonal
-- statement:
--   The T construction uses the sum norm hh J self le of orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNormHhJSelfLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNormHhJSelfLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_39.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormHhJSelfLe
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_08.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormHhJSelfLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_norm_hhJ_self_le_of_orthogonal : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool) (y : Fin n → Fin n → M) (In : Finset (Fin n)) (Cc Cs Nn : ℝ), (∀ s t, s ≠ t → hhJ ε (y s) (y t) = 0) → (∀ s ∈ In, 0 ≤ (hhJ ε (y s) (y s)).re) → ∑ c, ‖(∑ s ∈ In, y s) c‖ ^ 2 ≤ Cc ^ 2 * Nn → (∀ s, s ∉ In → ∑ c, ‖y s c‖ ^ 2 ≤ Cs ^ 2 * Nn) → ∑ s, ‖hhJ ε (y s) (y s)‖ ≤ (Cc ^ 2 + (Inᶜ.card : ℝ) * Cs ^ 2) * Nn := by sorry
