-- Prove2me | Theorems.hex_5e.hex_f9.Thm_RefractedLevy2010_Bridges_weakContinuousPathNormBound
-- name    : RefractedLevy2010.Bridges.weakContinuousPathNormBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:31.252669+00:00
-- url     : https://prove2.me/theorems/5ef956c6-a661-5f5a-b121-99037aa3e821
-- title:
--   A weak limit gives tight continuous path norms
-- statement:
--   A weak limit gives tight continuous path norms.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.weakContinuousPathNormBound {I : Type*} [MetricSpace I] [CompactSpace I]
    [MeasurableSpace C(I,ℝ)] [BorelSpace C(I,ℝ)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → C(I,ℝ)) (Y : Ω' → C(I,ℝ))
    (hLaw : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, P {ω | K ≤ ‖X n ω‖} ≤ ENNReal.ofReal η  := by sorry
