-- Prove2me | Theorems.hex_b8.hex_67.Thm_GlobalTheory_T_hook_translation_invariant
-- name    : GlobalTheory.T.hook_translation_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:25.535224+00:00
-- url     : https://prove2.me/theorems/b867a1c4-ffa3-4cb3-a7ff-f7f3ef2d19cd
-- title:
--   T: hook translation invariant
-- statement:
--   The T construction uses the hook translation invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hook_translation_invariant : ∀ (N k : ℕ) (a : ℝ), 2 ≤ k → k ≤ N → aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (hookR N k) = hookR N k ∧ aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (detE (rho N)) = detE (rho N) := by sorry
