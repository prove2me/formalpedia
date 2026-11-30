-- Prove2me | Theorems.hex_71.hex_28.Thm_GlobalTheory_T_finrank_range_idempotent_le_of_embedsInRegular
-- name    : GlobalTheory.T.finrank_range_idempotent_le_of_embedsInRegular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:33:27.633781+00:00
-- url     : https://prove2.me/theorems/7128a537-4617-5e17-9730-775a8b33f9b0
-- title:
--   T: finrank range idempotent le of embeds In Regular
-- statement:
--   The T construction uses the finrank range idempotent le of embeds In Regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeIdempotentLeOfEmbedsInRegularStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeIdempotentLeOfEmbedsInRegularStatement.lean#L6-L7

import Mathlib
import Definitions.hex_76.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeIdempotentLeOfEmbedsInRegular
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_89.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeIdempotentLeOfEmbedsInRegularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_range_idempotent_le_of_embedsInRegular : ∀ (K Γ V : Type) [Field K] [CharZero K] [Group Γ] [Finite Γ] [AddCommGroup V] [Module K V] (ρ : Representation K Γ V) (H : Subgroup Γ) (n : ℕ), EmbReg ρ H n → ∀ a : MonoidAlgebra K Γ, (∀ g, a.coeff g ≠ 0 → g ∈ H) → a * a = a → ∃ r : ℕ, (r : K) = (Nat.card H : K) * a.coeff 1 ∧ finrank K (LinearMap.range (ρ.asAlgebraHom a)) ≤ n * r := by sorry
