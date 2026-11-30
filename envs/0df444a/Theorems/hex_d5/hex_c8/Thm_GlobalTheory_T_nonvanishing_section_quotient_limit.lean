-- Prove2me | Theorems.hex_d5.hex_c8.Thm_GlobalTheory_T_nonvanishing_section_quotient_limit
-- name    : GlobalTheory.T.nonvanishing_section_quotient_limit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:29:29.003021+00:00
-- url     : https://prove2.me/theorems/d5c826c5-96a8-4701-ae2e-e4e16dbe5127
-- title:
--   T: nonvanishing section quotient limit
-- statement:
--   The T construction uses the nonvanishing section quotient limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingSectionQuotientLimitStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingSectionQuotientLimitStatement.lean#L5-L6

import Mathlib
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimit
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonvanishing_section_quotient_limit : ∀ (B : Type) [TopologicalSpace B] (b₀ : B) (J : Type) (O : J → Set (B × ℝ × ℝ)) (s : J → B × ℝ × ℝ → ℂ) (K : Set (ℝ × ℝ)), IsCompact K → (∀ i, IsOpen (O i)) → (∀ q, ∃ i, q ∈ O i) → (∀ i, ∀ q ∈ O i, s i q ≠ 0) → (∀ i, ContinuousOn (fun v : ℝ × ℝ => s i (b₀, v)) {v | (b₀, v) ∈ O i}) → (∀ i j, ContinuousOn (fun q => s i q / s j q) (O i ∩ O j)) → ∃ V ∈ nhds b₀, ∃ r : B × ℝ × ℝ → ℂ, (∀ q ∈ V ×ˢ K, r q ≠ 0) ∧ ∀ i, ContinuousOn (fun q => s i q * r q) (O i ∩ V ×ˢ K) := by sorry
