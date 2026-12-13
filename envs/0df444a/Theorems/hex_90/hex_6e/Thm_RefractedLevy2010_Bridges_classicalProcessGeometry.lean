-- Prove2me | Theorems.hex_90.hex_6e.Thm_RefractedLevy2010_Bridges_classicalProcessGeometry
-- name    : RefractedLevy2010.Bridges.classicalProcessGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:52:43.900543+00:00
-- url     : https://prove2.me/theorems/906e501d-1141-5a0a-b0b8-92d810f23489
-- title:
--   Classical path regularity, prestate measurability and exact jump increments
-- statement:
--   The base process is an adapted translate of its driver. Its true prestate is measurable and its jump increments equal the driver jumps.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalProcessGeometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) :
    let U := baseProcess X x
    Adapted 𝓕 U ∧ Regular U ∧ (∀ ω, U 0 ω = x) ∧
      Measurable (fun p : ℝ≥0 × Ω => leftValue U p.1 p.2) ∧
      (∀ ω, Measurable fun t : ℝ≥0 => X.X t ω-Function.leftLim (fun s => X.X s ω) t) ∧
      (∀ ω t, 0 < t → U t ω-leftValue U t ω =
        X.X t ω-Function.leftLim (fun s => X.X s ω) t)  := by sorry
