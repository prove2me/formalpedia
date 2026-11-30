-- Prove2me | Theorems.hex_78.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_integrableOn_ov
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.integrableOn_ov
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:37.424831+00:00
-- url     : https://prove2.me/theorems/786963ce-d189-54ec-b3a2-96626537d4d3
-- title:
--   Meas Off: integrable On ov
-- statement:
--   The Meas Off construction uses the integrable On ov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean#L198-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean#L198-L245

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.integrableOn_ov (A : FinHolAtlas e X) (P : ChartPartition A) {U : Set X}
    (Φ : Fin e → LocPot X) (hU : IsOpen U)
    (hcont : ∀ j, ContinuousOn (locDens A Φ j) (ov A U j))
    (hnn : ∀ j, ∀ y ∈ ov A U j, 0 ≤ locDens A Φ j y)
    (hch : ∀ j k, ∀ y ∈ ov A U j, (A.chart j).symm y ∈ (A.chart k).source →
      locDens A Φ j y = locDens A Φ k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det)
    {G : X → ℝ} (hG : Measurable G)
    (hI : ∀ k, IntegrableOn (fun y => G ((A.chart k).symm y) *
      (P.χ k ((A.chart k).symm y) * locDens A Φ k y)) (ov A U k)) (j : Fin A.n) :
    IntegrableOn (fun y => G ((A.chart j).symm y) * locDens A Φ j y) (ov A U j) := by sorry
