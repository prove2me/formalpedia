-- Prove2me | Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
-- name    : RefractedLevy2010.Bridges.bvScaleOriginExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:05:12.805709+00:00
-- url     : https://prove2.me/theorems/c47c0f76-0880-5b13-880e-53c56b9687b2
-- title:
--   Bounded-variation scale function value at the origin
-- statement:
--   Take the abelian limit of the scale transform and use the linear large-argument exponent asymptotic.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Filter Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.bvScaleOriginExact {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    W 0 = X.drift⁻¹  := by sorry
