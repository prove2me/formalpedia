-- Prove2me | Theorems.hex_a3.hex_97.Thm_GlobalTheory_ConvSer_SubstSum_Decay_pow
-- name    : GlobalTheory.ConvSer.SubstSum.Decay.pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:39.708859+00:00
-- url     : https://prove2.me/theorems/a397c454-6202-5dbb-9c79-9a7985ef10f1
-- title:
--   Decay: pow
-- statement:
--   The Decay construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L37-L41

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

theorem GlobalTheory.ConvSer.SubstSum.Decay.pow {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {S : MvPowerSeries τ K}
    (hS : Decay θ 1 S) (n : ℕ) : Decay θ n (S ^ n) := by sorry
