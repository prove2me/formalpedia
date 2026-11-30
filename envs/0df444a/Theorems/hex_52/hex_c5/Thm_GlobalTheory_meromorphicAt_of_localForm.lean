-- Prove2me | Theorems.hex_52.hex_c5.Thm_GlobalTheory_meromorphicAt_of_localForm
-- name    : GlobalTheory.meromorphicAt_of_localForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:54.164873+00:00
-- url     : https://prove2.me/theorems/52c5e7f7-5417-52db-8753-f6dc50c5419d
-- title:
--   Global Theory: meromorphic At of local Form
-- statement:
--   The Global Theory construction uses the meromorphic At of local Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicIdentityContinuation.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicIdentityContinuation.lean#L6-L20

import Mathlib
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.meromorphicAt_of_localForm {f : ℂ → ℂ} {s₀ : ℂ}
    (h : ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f s) ∧
      DifferentiableOn ℂ Hol U) : MeromorphicAt f s₀ := by sorry
