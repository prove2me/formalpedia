-- Prove2me | Theorems.hex_9a.hex_a8.Thm_RefractedLevy2010_Bridges_shiftedScaleInteriorLipschitz
-- name    : RefractedLevy2010.Bridges.shiftedScaleInteriorLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:26:01.876209+00:00
-- url     : https://prove2.me/theorems/9aa873eb-d67f-532e-9a9e-42e3d702e372
-- title:
--   The scale is locally Lipschitz at positive levels for both variation regimes
-- statement:
--   Translate away from zero and apply logarithmic scale-ratio monotonicity to obtain local Lipschitz bounds.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedScaleInteriorLipschitz {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0)) (q : ℝ) (hq : 0 ≤ q)
    (W₀ : ℝ → ℝ) (hW : IsScaleFunction X q W₀)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => W₀ (c₀+x)) (Icc a b)  := by sorry
