-- Prove2me | Theorems.hex_ae.hex_05.Thm_RefractedLevy2010_Bridges_negativePoissonLaplaceFunctional
-- name    : RefractedLevy2010.Bridges.negativePoissonLaplaceFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:05.991037+00:00
-- url     : https://prove2.me/theorems/ae05b3eb-60b6-57a2-be26-582f988b5516
-- title:
--   Exact Laplace functional of nonpositive weights on finite Poisson windows
-- statement:
--   Exact Laplace functional of nonpositive weights on finite Poisson windows.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped Topology ENNReal BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.negativePoissonLaplaceFunctional {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν] {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → ℝ × ℝ}
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hneg : ∀ z,f z≤0)
    (hPf : ∀ᵐ ω ∂P,Integrable f (poissonRandomMeasure K J ω))
    (hI : Integrable (fun z => Real.exp (f z)-1) (volume.prod ν))
    (hM : AEMeasurable (fun ω => ∫ z,f z ∂poissonRandomMeasure K J ω) P) :
    (∫ ω,Real.exp (∫ z,f z ∂poissonRandomMeasure K J ω) ∂P) =
    Real.exp (∫ z, (Real.exp (f z)-1) ∂(volume.prod ν))  := by sorry
