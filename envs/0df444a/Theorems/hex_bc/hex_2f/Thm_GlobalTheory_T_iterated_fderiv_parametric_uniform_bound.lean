-- Prove2me | Theorems.hex_bc.hex_2f.Thm_GlobalTheory_T_iterated_fderiv_parametric_uniform_bound
-- name    : GlobalTheory.T.iterated_fderiv_parametric_uniform_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:31:54.328021+00:00
-- url     : https://prove2.me/theorems/bc2fa25a-c6d0-4381-83e3-ac77aa078ff0
-- title:
--   T: iterated fderiv parametric uniform bound
-- statement:
--   The T construction uses the iterated fderiv parametric uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFderivParametricUniformBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFderivParametricUniformBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBound
import Mathlib
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iterated_fderiv_parametric_uniform_bound : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (ℝ × E)} {Φ : ℝ × E → F} {A : Set ℝ} {K : Set E}, IsOpen S → ContDiffOn ℝ ∞ Φ S → IsCompact A → IsCompact K → A ×ˢ K ⊆ S → ∀ k : ℕ, ∃ M : ℝ, ∀ ε ∈ A, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun y => Φ (ε, y)) x‖ ≤ M := by sorry
