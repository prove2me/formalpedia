-- Prove2me | Theorems.hex_86.hex_c6.Thm_RefractedLevy2010_Bridges_integratedLowerBranch
-- name    : RefractedLevy2010.Bridges.integratedLowerBranch
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:21.143689+00:00
-- url     : https://prove2.me/theorems/86c6238a-483d-5f3a-b78e-4d0b98702cef
-- title:
--   Integrated lower branch of the refracted kernel
-- statement:
--   Integrate the scale derivative over the observation level using absolute continuity and exchange the two finite integrals.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 850000

theorem RefractedLevy2010.Bridges.integratedLowerBranch {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q δ b x : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b) (hbx : b ≤ x)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    (∫ y in Icc 0 b,w W V δ b x y) =
      (∫ z in x-b..x,W z) + δ*(∫ z in b..x,V (x-z)*(W z-W (z-b)))  := by sorry
