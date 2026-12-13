-- Prove2me | Theorems.hex_7d.hex_f2.Thm_RefractedLevy2010_Bridges_fullResolventFromStrongApproximation
-- name    : RefractedLevy2010.Bridges.fullResolventFromStrongApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:46:46.676359+00:00
-- url     : https://prove2.me/theorems/7df2a83a-a35d-5c8e-9d0e-02d7052ce456
-- title:
--   Full resolvent follows from strong approximation and nonnegative limiting density
-- statement:
--   The canonical strong limit is atom-free and equals the solution by uniqueness. Combine the two interval mass limits and extend to Borel sets using finite-measure uniqueness.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.fullResolventFromStrongApproximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hn : ∀ᵐ y ∂volume, 0 ≤ fullDensity W V δ b p r x y) :
    HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x)  := by sorry
