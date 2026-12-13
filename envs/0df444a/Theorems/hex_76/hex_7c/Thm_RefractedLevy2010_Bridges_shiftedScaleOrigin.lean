-- Prove2me | Theorems.hex_76.hex_7c.Thm_RefractedLevy2010_Bridges_shiftedScaleOrigin
-- name    : RefractedLevy2010.Bridges.shiftedScaleOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:41:58.162725+00:00
-- url     : https://prove2.me/theorems/767c2997-d4c0-528b-9327-ca6b4459006d
-- title:
--   Origin of the perturbed scale function detects unbounded variation
-- statement:
--   Abelian asymptotics give a positive inverse drift in bounded variation and zero when the exponent is superlinear, using the same drift shift as the mission.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Filter Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.shiftedScaleOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (V : ℝ → ℝ) (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V) :
    V 0 = 0 ↔ ¬ X.BoundedVariation  := by sorry
