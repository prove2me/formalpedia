-- Prove2me | Theorems.hex_89.hex_e3.Thm_GlobalTheory_T_schwartz_continuous_of_seminorm_bounds
-- name    : GlobalTheory.T.schwartz_continuous_of_seminorm_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:36:36.265821+00:00
-- url     : https://prove2.me/theorems/89e3f140-024a-4cb6-a1be-3faeeb1caec6
-- title:
--   T: schwartz continuous of seminorm bounds
-- statement:
--   The T construction uses the schwartz continuous of seminorm bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzContinuousOfSeminormBoundsStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzContinuousOfSeminormBoundsStatement.lean#L6-L11

import Mathlib
import Definitions.hex_6e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBounds
import Mathlib
import Definitions.hex_72.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_continuous_of_seminorm_bounds : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace S]
    (f : S → SchwartzMap D ℂ),
    (∀ (n : ℕ) (x : D), Continuous fun s => iteratedFDeriv ℝ n (f s) x) →
    (∀ m n : ℕ, ∃ c : S → ℝ, Continuous c ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
    Continuous f := by sorry
