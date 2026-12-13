-- Prove2me | Theorems.hex_6d.hex_5d.Thm_RefractedLevy2010_Bridges_bvUpperExitAboveThreshold
-- name    : RefractedLevy2010.Bridges.bvUpperExitAboveThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:49:12.997472+00:00
-- url     : https://prove2.me/theorems/6d5d457d-49f2-5f21-a1bb-62232ee66812
-- title:
--   Upper exit from above the refraction threshold
-- statement:
--   Follow the shifted driver until threshold downcrossing, and combine upper passage, the lower mark, and the exact restarted upper payoff.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.bvUpperExitAboveThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hBelow : ∀ y ≤ b, p y = W y/W b*p b)
    (hRestart : ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) *
          (if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      V (x-b)/V (a-b) + (p b/W b)*(w W V δ b x 0 - V (x-b)/V (a-b)*w W V δ b a 0)  := by sorry
