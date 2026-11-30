-- Prove2me | Theorems.hex_a3.hex_fa.Thm_GlobalTheory_T_finite_span_function_interpolation_basis
-- name    : GlobalTheory.T.finite_span_function_interpolation_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:23:33.982338+00:00
-- url     : https://prove2.me/theorems/a3fa8274-0f50-4e78-9ab5-6957dcd97321
-- title:
--   T: finite span function interpolation basis
-- statement:
--   The T construction uses the finite span function interpolation basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSpanFunctionInterpolationBasisStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSpanFunctionInterpolationBasisStatement.lean#L5-L8

import Mathlib
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpanFunctionInterpolationBasis
import Mathlib
import Definitions.hex_9a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpanFunctionInterpolationBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_span_function_interpolation_basis : ∀ (Y : Type) (r : ℕ) (g : Fin r → Y → ℂ), ∃ (r' : ℕ) (g' : Fin r' → Y → ℂ) (c : Fin r' → Y),
    (∀ j, g' j ∈ Submodule.span ℂ (Set.range g)) ∧
    ∀ φ ∈ Submodule.span ℂ (Set.range g), ∀ y, φ y = ∑ j, φ (c j) * g' j y := by sorry
