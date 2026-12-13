-- Prove2me | Theorems.hex_c0.hex_40.Thm_RefractedLevy2010_Bridges_upperDensityPositive
-- name    : RefractedLevy2010.Bridges.upperDensityPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:26:23.444894+00:00
-- url     : https://prove2.me/theorems/c0400615-4600-53de-a8dd-b1ff4dec534e
-- title:
--   Upper-killed refracted resolvent at positive discount
-- statement:
--   Translate and exhaust the lower boundary in the exact two-sided density and pass the translated scale ratios to their limit.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem RefractedLevy2010.Bridges.upperDensityPositive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hxa : x ≤ a) (hba : b ≤ a) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U q (upper U a) (upDensity W V δ b p a x)  := by sorry
