-- Prove2me | Theorems.hex_ce.hex_a7.Thm_RefractedLevy2010_Bridges_theorem6BandFromStrongApproximation
-- name    : RefractedLevy2010.Bridges.theorem6BandFromStrongApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:46.003578+00:00
-- url     : https://prove2.me/theorems/cea7ccb4-eb77-5dc4-8521-177ce9463570
-- title:
--   The exact general finite-band formula follows from genuine bounded-variation strong approximation
-- statement:
--   The exact general finite-band formula follows from genuine bounded-variation strong approximation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 600000

theorem RefractedLevy2010.Bridges.theorem6BandFromStrongApproximation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] (hC : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0<q)
    (hUBV : ¬ X.BoundedVariation) (ha : 0<a) (hb : 0≤b) (hba : b≤a)
    (hx : 0≤x) (hxa : x≤a)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) [∀ n,(𝓕n n).IsRightContinuous]
    (hCn : ∀ n (A : Set Ω),P A=0 → MeasurableSet[𝓕n n 0] A)
    (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n)) (hA : StrongApprox X Xn δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n,IsSolution (Xn n) δ b x (Un n))
    (hUoc : UniformOnCompacts P Un U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ b a x)  := by sorry
