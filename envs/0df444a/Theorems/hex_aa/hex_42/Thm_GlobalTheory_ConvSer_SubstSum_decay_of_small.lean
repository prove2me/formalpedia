-- Prove2me | Theorems.hex_aa.hex_42.Thm_GlobalTheory_ConvSer_SubstSum_decay_of_small
-- name    : GlobalTheory.ConvSer.SubstSum.decay_of_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:02.778847+00:00
-- url     : https://prove2.me/theorems/aa422847-f62c-48c1-b5ef-f44f0737cbc8
-- title:
--   Subst Sum: decay of small
-- statement:
--   The Subst Sum construction uses the decay of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L55-L65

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
omit [IsUltrametricDist K]

theorem GlobalTheory.ConvSer.SubstSum.decay_of_small {θ : ℝ} {S : MvPowerSeries τ K} (hS : Intg S)
    (hθ : ‖MvPowerSeries.constantCoeff S‖ ≤ θ) : Decay θ 1 S := by sorry
