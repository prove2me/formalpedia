-- Prove2me | Theorems.hex_ce.hex_74.Thm_KLP2012_Bridges_classicalLowerValue
-- name    : KLP2012.Bridges.classicalLowerValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:34:00.589337+00:00
-- url     : https://prove2.me/theorems/ce741b8a-5169-528f-96f0-9df6d4cb2760
-- title:
--   Classical lower passage transform on the original Lévy law
-- statement:
--   The exact strict downward discounted first-passage identity holds on the original filtered spectrally negative Lévy law. Transport the Chapter 8 transform through the canonical path law; identify the two scale functions with signed Laplace uniqueness.
-- source:
--   Kyprianou (2006), Chapter 8, one-sided downward passage.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.classicalLowerValue {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 < q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x : ℝ) (hx : 0≤x) :
    Measurable (lower X.X (-x)) ∧
      exitValue P q (lower X.X (-x)) Set.univ = Zscale q W x - q/p*W x  := by sorry
