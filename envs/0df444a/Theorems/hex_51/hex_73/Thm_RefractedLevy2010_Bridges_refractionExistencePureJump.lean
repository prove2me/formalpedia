-- Prove2me | Theorems.hex_51.hex_73.Thm_RefractedLevy2010_Bridges_refractionExistencePureJump
-- name    : RefractedLevy2010.Bridges.refractionExistencePureJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:00:13.742505+00:00
-- url     : https://prove2.me/theorems/5173ddd3-c80b-5de6-992c-33ed7181ae73
-- title:
--   Strong refracted solution for pure-jump unbounded variation
-- statement:
--   Construct an adapted jointly measurable, cadlag solution for the actual pure-jump driver of unbounded variation. A valid route uses source-faithful bounded-variation truncations, uniform convergence, and the atom-free limit; do not assume the conclusion in an approximation predicate.
-- source:
--   Kyprianou and Loeffen (2010), Theorem 1, Remark 2, and Sections 3 and 6.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.refractionExistencePureJump
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hgaussian : X.σ = 0) (hUBV : ¬ X.BoundedVariation)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U := by sorry
