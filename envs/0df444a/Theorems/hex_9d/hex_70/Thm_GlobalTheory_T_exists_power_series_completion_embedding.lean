-- Prove2me | Theorems.hex_9d.hex_70.Thm_GlobalTheory_T_exists_power_series_completion_embedding
-- name    : GlobalTheory.T.exists_power_series_completion_embedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:40.010025+00:00
-- url     : https://prove2.me/theorems/9d700f43-9cd3-49e4-a544-70b4f2b18249
-- title:
--   T: exists power series completion embedding
-- statement:
--   The T construction uses the exists power series completion embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowerSeriesCompletionEmbeddingStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowerSeriesCompletionEmbeddingStatement.lean#L5-L6

import Mathlib
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_power_series_completion_embedding : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A), Q.IsMaximal → Q ≠ ⊥ → ∃ (σ : A →ₐ[k] PowerSeries k) (π : A), σ π = PowerSeries.X ∧ Function.Injective σ ∧ (∀ (m : ℕ) (u : A), u ∈ Q ^ m ↔ (PowerSeries.X : PowerSeries k) ^ m ∣ σ u) ∧ ∀ (m : ℕ) (φ : PowerSeries k), ∃ u : A, (PowerSeries.X : PowerSeries k) ^ m ∣ φ - σ u := by sorry
