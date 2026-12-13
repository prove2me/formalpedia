-- Prove2me | Theorems.hex_c0.hex_b4.Thm_RefractedLevy2010_Bridges_finiteNegativePRMWindow
-- name    : RefractedLevy2010.Bridges.finiteNegativePRMWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:06.116536+00:00
-- url     : https://prove2.me/theorems/c0b4683c-eeb2-5f9e-ae02-08885a1fb3ef
-- title:
--   Finite negative Poisson strip has exact transform and evaluation-sigma measurability
-- statement:
--   Finite negative Poisson strip has exact transform and evaluation-sigma measurability.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.finiteNegativePRMWindow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → ℝ × ℝ}
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (B : Set ℝ) (hB : MeasurableSet B) (hs : B⊆Iic 0) (hBf : ν B<⊤)
    (s t : ℝ) (hst : s≤t) :
    let H := Ioc s t ×ˢ B
    let G (z : ℝ × ℝ) := ENNReal.ofReal (-z.2)
    let F (ω : Ω) := -(∫⁻ z in H,G z ∂poissonRandomMeasure K J ω).toReal
    Measurable[prmEvalSigma K J (volume.prod ν) H] F ∧
    (∀ᵐ ω ∂P, F ω=∫ z in H,z.2 ∂poissonRandomMeasure K J ω) ∧
    ∀ θ≥0,(∫ ω,Real.exp (θ*F ω) ∂P)=
      Real.exp ((t-s)*(∫ y in B,Real.exp (θ*y)-1 ∂ν))  := by sorry
