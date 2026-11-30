-- Prove2me | Theorems.hex_92.hex_e7.Thm_GlobalTheory_CompanionTheory_Loj_iteratedDeriv_line
-- name    : GlobalTheory.CompanionTheory.Loj.iteratedDeriv_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:33.182405+00:00
-- url     : https://prove2.me/theorems/92e73d2c-81e8-47ce-a82a-d845a7f997d8
-- title:
--   Loj: iterated Deriv line
-- statement:
--   The Loj construction uses the iterated Deriv line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L84-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L84-L102

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CompanionTheory.Loj.iteratedDeriv_line {U : Set E} (hU : IsOpen U) {g : E → ℂ}
    (hg : ∀ y ∈ U, AnalyticAt ℂ g y) (y v : E) (k : ℕ) :
    ∀ z : ℂ, y + z • v ∈ U →
      iteratedDeriv k (fun ζ : ℂ => g (y + ζ • v)) z = ((dirDeriv v)^[k] g) (y + z • v) := by sorry
