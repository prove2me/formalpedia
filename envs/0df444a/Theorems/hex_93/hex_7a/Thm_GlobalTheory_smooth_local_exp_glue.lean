-- Prove2me | Theorems.hex_93.hex_7a.Thm_GlobalTheory_smooth_local_exp_glue
-- name    : GlobalTheory.smooth_local_exp_glue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:23.582572+00:00
-- url     : https://prove2.me/theorems/937a7098-ff26-513b-82d8-ffdca930b004
-- title:
--   Global Theory: smooth local exp glue
-- statement:
--   The Global Theory construction uses the smooth local exp glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSmoothPotentialGlue.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSmoothPotentialGlue.lean#L7-L35

import Mathlib
import Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlue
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
open GlobalTheory

theorem GlobalTheory.smooth_local_exp_glue : ∀ {e : ℕ} (N c : (Fin e → ℂ) → ℝ) (B : Set (Fin e → ℂ)), IsOpen B → Dense {z | c z ≠ 0} → (∀ z0 ∈ B, ∃ V : Set (Fin e → ℂ), IsOpen V ∧ z0 ∈ V ∧ ∃ F : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ F V ∧ ∀ z ∈ V ∩ B, N z = c z * Real.exp (-F z)) → ∃ f : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ f B ∧ ∀ z ∈ B, N z = c z * Real.exp (-f z) := by sorry
