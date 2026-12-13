-- Prove2me | Theorems.hex_b4.hex_62.Thm_RefractedLevy2010_Bridges_upperAtStableClocksFromStrongApproximation
-- name    : RefractedLevy2010.Bridges.upperAtStableClocksFromStrongApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:59:33.159042+00:00
-- url     : https://prove2.me/theorems/b46237e6-3fc6-58ca-9b81-2b45cf80a3c6
-- title:
--   Exact upper-first exit identity at stable clocks under strong approximation
-- statement:
--   Exact upper-first exit identity at stable clocks under strong approximation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.upperAtStableClocksFromStrongApproximation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (hUBV : ¬ X.BoundedVariation) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) [∀ n,(𝓕n n).IsRightContinuous]
    (hCn : ∀ n (A : Set Ω),P A=0 → MeasurableSet[𝓕n n 0] A)
    (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n)) (hA : StrongApprox X Xn δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n,IsSolution (Xn n) δ b x (Un n))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hClock : ∀ᵐ ω ∂P,
      Tendsto (fun n => lower (Un n) 0 ω) atTop (𝓝 (lower U 0 ω)) ∧
      Tendsto (fun n => upper (Un n) a ω) atTop (𝓝 (upper U a ω))) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0/w W V δ b a 0  := by sorry
