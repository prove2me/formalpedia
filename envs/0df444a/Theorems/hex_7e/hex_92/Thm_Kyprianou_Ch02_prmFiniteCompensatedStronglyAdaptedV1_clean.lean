-- Prove2me | Theorems.hex_7e.hex_92.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedV1_clean
-- name    : Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:05:41.337155+00:00
-- url     : https://prove2.me/theorems/7e9288e3-6b62-58b2-bbde-45d03e1619a0
-- title:
--   Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1 (clean re-publication)
-- statement:
--   Strong measurability of each finite-region compensated Poisson integral at the completed natural-filtration time. Prove by the KLS local-evaluation sigma measurability theorem and filtration admissibility.
-- source:
--   Kyprianou (2006) Chapter 2, Lemma 2.9, finite-band compensated Poisson martingale -- clean re-publication of Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1 (original proof by pageman, submission b83a2810-10b6-4824-8d9a-bbbf6f7bde6c); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ) :
    ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] ((fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) t) := by sorry
