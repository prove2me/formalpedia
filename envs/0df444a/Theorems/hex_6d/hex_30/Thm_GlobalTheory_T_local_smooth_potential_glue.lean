-- Prove2me | Theorems.hex_6d.hex_30.Thm_GlobalTheory_T_local_smooth_potential_glue
-- name    : GlobalTheory.T.local_smooth_potential_glue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:29:32.732347+00:00
-- url     : https://prove2.me/theorems/6d307d3c-11c7-41d0-a8e2-e6e14adc881d
-- title:
--   T: local smooth potential glue
-- statement:
--   The T construction uses the local smooth potential glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSmoothPotentialGlueStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSmoothPotentialGlueStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlue
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_smooth_potential_glue : ∀ {e : ℕ} (N c : (Fin e → ℂ) → ℝ) (B : Set (Fin e → ℂ)), IsOpen B → Dense {z | c z ≠ 0} → (∀ z0 ∈ B, ∃ V : Set (Fin e → ℂ), IsOpen V ∧ z0 ∈ V ∧ ∃ F : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ F V ∧ ∀ z ∈ V ∩ B, N z = c z * Real.exp (-F z)) → ∃ f : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ f B ∧ ∀ z ∈ B, N z = c z * Real.exp (-f z) := by sorry
