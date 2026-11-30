-- Prove2me | Theorems.hex_ae.hex_62.Thm_GlobalTheory_T_uniform_derivative_approx
-- name    : GlobalTheory.T.uniform_derivative_approx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:38:57.214885+00:00
-- url     : https://prove2.me/theorems/ae62268b-1998-5277-be1b-88a969498136
-- title:
--   T: uniform derivative approx
-- statement:
--   The T construction uses the uniform derivative approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformDerivativeApproxStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformDerivativeApproxStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApprox
import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApproxStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Metric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniform_derivative_approx : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E × E → E) (U : Set (E × E)), IsOpen U → ContDiffOn ℝ 1 F U → ∀ (K : Set E), IsCompact K → (∀ z ∈ K, (z, (0 : E)) ∈ U) → (∀ z ∈ K, ∀ η : E, HasDerivAt (fun s : ℝ => F (z, s • η)) η 0) → ∀ (ε : ℝ), 0 < ε → ∃ δ > 0, ∃ L : E → E → E →L[ℝ] E, ∀ z ∈ K, ∀ η : E, ‖η‖ ≤ δ → (z, η) ∈ U ∧ HasFDerivAt (fun η' => F (z, η')) (L z η) η ∧ ‖L z η - ContinuousLinearMap.id ℝ E‖ ≤ ε := by sorry
