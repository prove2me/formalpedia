-- Prove2me | Theorems.hex_63.hex_dd.Thm_GlobalTheory_ConvSer_SubstSum_exists_decay
-- name    : GlobalTheory.ConvSer.SubstSum.exists_decay
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:48.406835+00:00
-- url     : https://prove2.me/theorems/63dd2464-3819-579a-8c5b-9557b4d0c669
-- title:
--   Subst Sum: exists decay
-- statement:
--   The Subst Sum construction uses the exists decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L67-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L67-L88

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}

theorem GlobalTheory.ConvSer.SubstSum.exists_decay {σ : Type} [Fintype σ] (s : σ → MvPowerSeries τ K) (hs : ∀ i, Small (s i)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (ν : σ →₀ ℕ) (μ : τ →₀ ℕ),
      ‖MvPowerSeries.coeff μ (∏ i, s i ^ ν i)‖ ≤ θ ^ (ν.degree - μ.degree) := by sorry
