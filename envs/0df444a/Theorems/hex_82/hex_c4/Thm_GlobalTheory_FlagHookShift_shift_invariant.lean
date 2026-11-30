-- Prove2me | Theorems.hex_82.hex_c4.Thm_GlobalTheory_FlagHookShift_shift_invariant
-- name    : GlobalTheory.FlagHookShift.shift_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:27.606549+00:00
-- url     : https://prove2.me/theorems/82c4a540-7abb-4a48-b2f3-abdb9b2c9bfc
-- title:
--   Flag Hook Shift: shift invariant
-- statement:
--   The Flag Hook Shift construction uses the shift invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L184-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L184-L193

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHookShift

theorem GlobalTheory.FlagHookShift.shift_invariant : ∀ (N k : ℕ) (a : ℝ), 2 ≤ k → k ≤ N →
    aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (hookR N k) = hookR N k ∧
    aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (detE (rho N)) = detE (rho N) := by sorry
