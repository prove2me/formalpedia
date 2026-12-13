-- Prove2me | Theorems.hex_89.hex_aa.Thm_RefractedLevy2010_Bridges_integratedBandDensity
-- name    : RefractedLevy2010.Bridges.integratedBandDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:57.728653+00:00
-- url     : https://prove2.me/theorems/89aa5d43-bc2d-5dd7-b0b6-22fc6c7994b8
-- title:
--   Exact integrated band resolvent density
-- statement:
--   Integrate the two supported kernel terms and express their masses by the refracted Z function.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.integratedBandDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    Integrable (bandDensity W V δ b a x) volume ∧
    q * (∫ y, bandDensity W V δ b a x y) =
      w W V δ b x 0 / w W V δ b a 0 * (z W V q δ b a-1)-(z W V q δ b x-1)  := by sorry
