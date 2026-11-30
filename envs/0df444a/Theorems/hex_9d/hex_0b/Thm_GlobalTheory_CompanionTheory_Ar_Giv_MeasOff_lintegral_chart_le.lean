-- Prove2me | Theorems.hex_9d.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_lintegral_chart_le
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.lintegral_chart_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:40.092496+00:00
-- url     : https://prove2.me/theorems/9d0b9738-2d65-5581-84b0-de12ce8bb22d
-- title:
--   Meas Off: lintegral chart le
-- statement:
--   The Meas Off construction uses the lintegral chart le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean#L120-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean#L120-L196

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.lintegral_chart_le (A : FinHolAtlas e X) {U : Set X} (Φ : Fin e → LocPot X)
    (hU : IsOpen U) (hnn : ∀ j, ∀ y ∈ ov A U j, 0 ≤ locDens A Φ j y)
    (hch : ∀ j k, ∀ y ∈ ov A U j, (A.chart j).symm y ∈ (A.chart k).source →
      locDens A Φ j y = locDens A Φ k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det)
    (j k : Fin A.n) (H : X → ENNReal) (hH : ∀ x, x ∉ (A.chart k).source → H x = 0) :
    ∫⁻ y in ov A U j, H ((A.chart j).symm y) * ENNReal.ofReal (locDens A Φ j y) ≤
      ∫⁻ z in ov A U k, H ((A.chart k).symm z) * ENNReal.ofReal (locDens A Φ k z) := by sorry
