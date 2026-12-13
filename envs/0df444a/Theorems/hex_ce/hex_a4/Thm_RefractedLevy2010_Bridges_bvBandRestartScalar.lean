-- Prove2me | Theorems.hex_ce.hex_a4.Thm_RefractedLevy2010_Bridges_bvBandRestartScalar
-- name    : RefractedLevy2010.Bridges.bvBandRestartScalar
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:05.403194+00:00
-- url     : https://prove2.me/theorems/cea411ff-72c6-5243-a07a-51a03df9bd78
-- title:
--   Real above-threshold restart payoff by exact shifted scale marks
-- statement:
--   Integrate the exact translated lower mark and use the below-threshold recurrence for the restart state.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.bvBandRestartScalar {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (D : Set ℝ) (hD : MeasurableSet D) (hDsub : D ⊆ Icc 0 b)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) (p : ℝ → ℝ) (R : ℝ)
    (hp : ∀ y ≤ b, p y = W y*R-(∫ s in D,W (y-s))) :
    let A := {ω | lower U b ω < upper U a ω}
    let β := V (x-b)/V (a-b)
    (∫ ω in A, Real.exp (-q*(lower U b ω).toReal)*p (U (lower U b ω).toNNReal ω) ∂P) =
      R*(w W V δ b x 0 - β*w W V δ b a 0) -
        ∫ y in D,w W V δ b x y - β*w W V δ b a y  := by sorry
