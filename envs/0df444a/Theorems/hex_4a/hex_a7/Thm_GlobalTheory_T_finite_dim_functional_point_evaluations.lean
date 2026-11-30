-- Prove2me | Theorems.hex_4a.hex_a7.Thm_GlobalTheory_T_finite_dim_functional_point_evaluations
-- name    : GlobalTheory.T.finite_dim_functional_point_evaluations
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:23:06.305848+00:00
-- url     : https://prove2.me/theorems/4aa7fd3b-abcc-48d8-956c-dbd1882004e7
-- title:
--   T: finite dim functional point evaluations
-- statement:
--   The T construction uses the finite dim functional point evaluations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimFunctionalPointEvaluationsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimFunctionalPointEvaluationsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimFunctionalPointEvaluations
import Mathlib
import Definitions.hex_d5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimFunctionalPointEvaluationsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_dim_functional_point_evaluations : ∀ (Xt : Type) (S : Submodule ℂ (Xt → ℂ)) [FiniteDimensional ℂ S] (l : S →ₗ[ℂ] ℂ), ∃ (n : ℕ) (x : Fin n → Xt) (c : Fin n → ℂ), ∀ f : S, l f = ∑ i, c i * (f : Xt → ℂ) (x i) := by sorry
