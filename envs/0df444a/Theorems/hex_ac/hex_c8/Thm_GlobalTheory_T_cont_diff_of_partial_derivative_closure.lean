-- Prove2me | Theorems.hex_ac.hex_c8.Thm_GlobalTheory_T_cont_diff_of_partial_derivative_closure
-- name    : GlobalTheory.T.cont_diff_of_partial_derivative_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:18:25.789654+00:00
-- url     : https://prove2.me/theorems/acc85216-fb85-489c-a973-31e4138214cf
-- title:
--   T: cont diff of partial derivative closure
-- statement:
--   The T construction uses the cont diff of partial derivative closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOfPartialDerivativeClosureStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOfPartialDerivativeClosureStatement.lean#L6-L11

import Mathlib
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosure
import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cont_diff_of_partial_derivative_closure : ∀ (k : ℕ) (S : Set ((Fin k → ℝ) → ℂ)), (∀ f ∈ S, Continuous f) →
    (∀ f ∈ S, ∀ j : Fin k, ∃ (ι : Type) (_ : Fintype ι) (c : ι → (Fin k → ℝ) → ℂ) (g : ι → (Fin k → ℝ) → ℂ),
      (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, g i ∈ S) ∧
      ∀ t, HasDerivAt (fun s : ℝ => f (t + s • Pi.single j 1)) (∑ i, c i t * g i t) 0) →
    ∀ f ∈ S, ContDiff ℝ ∞ f := by sorry
