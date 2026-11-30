-- Prove2me | Theorems.hex_78.hex_e5.Thm_GlobalTheory_T_polynomial_multiple_in_submodule
-- name    : GlobalTheory.T.polynomial_multiple_in_submodule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:11.568216+00:00
-- url     : https://prove2.me/theorems/78e5f352-131f-57a5-ae33-bbbc762dfe94
-- title:
--   T: polynomial multiple in submodule
-- statement:
--   The T construction uses the polynomial multiple in submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialMultipleInSubmoduleStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialMultipleInSubmoduleStatement.lean#L6-L11

import Mathlib
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialMultipleInSubmodule
import Mathlib
import Definitions.hex_45.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialMultipleInSubmoduleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_multiple_in_submodule : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Submodule ℂ (SchwartzMap V ℂ)) (g : SchwartzMap V ℂ), g ∈ N →
    (∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) →
    ∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℂ),
      ∃ f ∈ N, ∀ x, f x = M (fun _ => x) * g x := by sorry
