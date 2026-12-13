-- Prove2me | Theorems.hex_4a.hex_d9.Thm_RefractedLevy2010_Bridges_classicalOneSidedRootTransform
-- name    : RefractedLevy2010.Bridges.classicalOneSidedRootTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:25:58.527923+00:00
-- url     : https://prove2.me/theorems/4ad96bf4-8a4d-5c50-97ec-00f6a2e2100e
-- title:
--   Positive-level upper passage has the exact inverse-root discount transform
-- statement:
--   Transfer the actual path to the Chapter 8 source model. The native and source strict passage clocks agree, preserving the inverse-root exponential.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.classicalOneSidedRootTransform {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (ha : 0 ≤ a) :
    Measurable (upper X.X a) ∧
      exitValue P q (upper X.X a) Set.univ = Real.exp (-p*a)  := by sorry
