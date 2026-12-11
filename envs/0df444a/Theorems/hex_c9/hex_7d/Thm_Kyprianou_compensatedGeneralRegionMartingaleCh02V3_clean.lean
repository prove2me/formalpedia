-- Prove2me | Theorems.hex_c9.hex_7d.Thm_Kyprianou_compensatedGeneralRegionMartingaleCh02V3_clean
-- name    : Kyprianou.compensatedGeneralRegionMartingaleCh02V3_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:13:30.750392+00:00
-- url     : https://prove2.me/theorems/c97d91c8-6f9d-5592-893e-22ff2770a4f8
-- title:
--   Kyprianou.compensatedGeneralRegionMartingaleCh02V3 (clean re-publication)
-- statement:
--   For every measurable B of finite Levy intensity and integrable jump sizes, the centred Poisson jump integral is a martingale relative to the completed natural filtration. Under the additional L2 moment condition it is square-integrable. The small-jump cutoff theorem already published is retained as a useful narrower consequence.
-- source:
--   Kyprianou (2006), Lemma 2.9(i)-(ii), pp. 45-46 -- clean re-publication of Kyprianou.compensatedGeneralRegionMartingaleCh02V3 (original proof by WillR, submission b1108e6c-c2b5-4b81-93ff-7ff7e7c25998); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou

theorem compensatedGeneralRegionMartingaleCh02V3_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B)) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ ∧
      MeasureTheory.Martingale
        (fun (t : ℝ≥0) ω =>
          (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B),
             z.2 ∂(N.N ω)) -
          (t : ℝ) * (∫ x in B, x ∂ν)) ℱ P ∧
      (MemLp (fun x : ℝ => x) 2 (ν.restrict B) →
       ∀ t : ℝ≥0, MemLp
         (fun ω =>
           (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B),
              z.2 ∂(N.N ω)) -
           (t : ℝ) * (∫ x in B, x ∂ν)) 2 P)
    := by sorry

end Kyprianou
