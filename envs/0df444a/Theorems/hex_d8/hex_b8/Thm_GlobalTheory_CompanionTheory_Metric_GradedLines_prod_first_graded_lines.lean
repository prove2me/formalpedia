-- Prove2me | Theorems.hex_d8.hex_b8.Thm_GlobalTheory_CompanionTheory_Metric_GradedLines_prod_first_graded_lines
-- name    : GlobalTheory.CompanionTheory.Metric.GradedLines.prod_first_graded_lines
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:25.673171+00:00
-- url     : https://prove2.me/theorems/d8b8552c-e086-46b5-a7c1-6d52abb3a7bc
-- title:
--   Graded Lines: prod first graded lines
-- statement:
--   The Graded Lines construction uses the prod first graded lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProdIicBlockDiagDetFactors.lean#L26-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProdIicBlockDiagDetFactors.lean#L26-L58

import Mathlib
import Definitions.hex_a6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.GradedLines

theorem GlobalTheory.CompanionTheory.Metric.GradedLines.prod_first_graded_lines :
    ∀ (Φ : Type) [CommMonoid Φ] (p q : ℕ) (tW : Fin p → Φ) (tO : Fin q → Φ) (G : Fin (p + q) → Φ), (∀ (i : Fin (p + q)) (h : (i : ℕ) < p), G i = tW ⟨i, h⟩) → (∀ (i : Fin (p + q)) (h : p ≤ (i : ℕ)), G i = tO ⟨(i : ℕ) - p, by have := i.2; omega⟩) → ∀ i : Fin (p + q), (∀ h : (i : ℕ) < p, ∏ k ∈ Finset.Iic i, G k = ∏ l : Fin ((i : ℕ) + 1), tW (Fin.castLE h l)) ∧ (∀ h : p ≤ (i : ℕ), ∏ k ∈ Finset.Iic i, G k = (∏ l, tW l) * ∏ l : Fin ((i : ℕ) - p + 1), tO (Fin.castLE (by have := i.2; omega) l)) := by sorry
