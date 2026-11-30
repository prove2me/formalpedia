-- Prove2me | Theorems.hex_50.hex_92.Thm_GlobalTheory_frame_extend_near_fibre
-- name    : GlobalTheory.frame_extend_near_fibre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:33.593114+00:00
-- url     : https://prove2.me/theorems/50927be0-b5e2-5df2-9f7f-d7c59dfb5fc6
-- title:
--   Global Theory: frame extend near fibre
-- statement:
--   The Global Theory construction uses the frame extend near fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingSectionQuotientLimit.lean#L23-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingSectionQuotientLimit.lean#L23-L102

import Mathlib
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open GlobalTheory

theorem GlobalTheory.frame_extend_near_fibre : ∀ (B : Type) [TopologicalSpace B] (b₀ : B) (J : Type)
    (O : J → Set (B × ℝ × ℝ)) (s : J → B × ℝ × ℝ → ℂ) (K : Set (ℝ × ℝ)), IsCompact K →
    (∀ i, IsOpen (O i)) → (∀ q, ∃ i, q ∈ O i) → (∀ i, ∀ q ∈ O i, s i q ≠ 0) →
    (∀ i, ContinuousOn (fun v : ℝ × ℝ => s i (b₀, v)) {v | (b₀, v) ∈ O i}) →
    (∀ i j, ContinuousOn (fun q => s i q / s j q) (O i ∩ O j)) →
    ∃ V ∈ nhds b₀, ∃ r : B × ℝ × ℝ → ℂ, (∀ q ∈ V ×ˢ K, r q ≠ 0) ∧
      ∀ i, ContinuousOn (fun q => s i q * r q) (O i ∩ V ×ˢ K) := by sorry
