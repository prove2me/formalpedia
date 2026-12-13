-- Prove2me | Theorems.hex_6c.hex_d9.Thm_RefractedLevy2010_Bridges_bvBandOccupationBelow
-- name    : RefractedLevy2010.Bridges.bvBandOccupationBelow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:00.354856+00:00
-- url     : https://prove2.me/theorems/6cd9ff33-bc74-5e4a-98b0-4c3c4ac19784
-- title:
--   Bounded-variation band occupation from below the threshold
-- statement:
--   Use the classical killed band density before the threshold and restart from the attained reserve at the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.bvBandOccupationBelow {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 < b) (hba : b < a) (hx : 0 ≤ x) (hxb : x ≤ b)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (B : Set ℝ) (hB : MeasurableSet B) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hp : occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B = ENNReal.ofReal (p x))
    (hRestart : ∀ (T : Ω → ℝ≥0∞), IsStoppingTime 𝓕 T →
        let K := fun ω => min (lower U 0 ω) (upper U a ω)
        let A := {ω | T ω < K ω}
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)) :
    ENNReal.ofReal (p x) =
      (∫⁻ y in B, ENNReal.ofReal (baseDensity W b x y)) +
        ENNReal.ofReal ((W x/W b)*p b)  := by sorry
