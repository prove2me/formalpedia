-- Prove2me | Theorems.hex_72.hex_1b.Thm_GlobalTheory_CompanionTheory_Metric_GradedLines_prod_Iic_eq_prod_castLE
-- name    : GlobalTheory.CompanionTheory.Metric.GradedLines.prod_Iic_eq_prod_castLE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:20.473356+00:00
-- url     : https://prove2.me/theorems/721b2672-e962-5bec-a6e7-02e0e01791d6
-- title:
--   Graded Lines: prod Iic eq prod cast LE
-- statement:
--   The Graded Lines construction uses the prod Iic eq prod cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProdIicBlockDiagDetFactors.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProdIicBlockDiagDetFactors.lean#L7-L24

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

theorem GlobalTheory.CompanionTheory.Metric.GradedLines.prod_Iic_eq_prod_castLE {Φ : Type} [CommMonoid Φ] {N : ℕ} (G : Fin N → Φ)
    (i : Fin N) (n : ℕ) (hn : n ≤ N) (hin : n = (i : ℕ) + 1) :
    ∏ k ∈ Finset.Iic i, G k = ∏ l : Fin n, G (Fin.castLE hn l) := by sorry
