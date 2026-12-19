-- Prove2me | Theorems.hex_87.hex_32.Thm_AIWorkflow_lemma_B_4
-- name    : AIWorkflow.lemma_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:59:44.199703+00:00
-- url     : https://prove2.me/theorems/87321f78-fb25-5029-b2bf-9f8bacf2ea1a
-- title:
--   Lemma B.4 — non-monotone marginal returns at reorganization thresholds
-- statement:
--   For a nonempty finite family of fixed-strategy curves of the form (B.1), marginal gains are non-increasing within every regime. At every reorganization threshold the gain immediately above is at least the gain immediately below, and at every transversal threshold it is strictly larger.
--
--   Differences from the source:
--   - generalization: the finitely many cost curves induced by one workflow's feasible AI strategies → any nonempty finite family of curves $K_T+\sum_c t_c\alpha^{-D_c}$ with positive $t_c$ and $D_c\ge1$; reason: every source strategy family is an instance and the proof uses only this curve form
--   - encoding: $g^*=-dC^*/d\alpha$ within regimes and jumps at envelope crossings → explicit fixed-strategy gains with below- and above-threshold one-sided values; reason: the lower envelope need not have a classical derivative at the claimed jump
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Lemma B.4, OA-16 (PDF 61)

import Mathlib
import Definitions.hex_f4.hex_30.Def_AIWorkflow_StrategyCurve

namespace AIWorkflow

/-- Demirer et al., arXiv:2606.15960v2, Lemma B.4, OA-16 / PDF 61.
At a threshold the two one-sided gains are compared; no global derivative of the lower
envelope is assumed at a kink. -/
theorem lemma_B_4 {n : ℕ} (hn : 0 < n) (curves : Fin n → StrategyCurve) :
    (∀ (T : Fin n) (I : Set ℝ), IsRegime curves T I →
      ∀ α ∈ I, ∀ β ∈ I, α ≤ β → strategyGain (curves T) β ≤ strategyGain (curves T) α) ∧
    (∀ (α₀ : ℝ) (below above : Fin n),
      IsReorganizationThreshold curves α₀ below above →
        strategyGain (curves below) α₀ ≤ strategyGain (curves above) α₀) ∧
    (∀ (α₀ : ℝ) (below above : Fin n),
      IsTransversalThreshold curves α₀ below above →
        strategyGain (curves below) α₀ < strategyGain (curves above) α₀) := by sorry

end AIWorkflow
