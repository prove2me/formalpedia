-- Prove2me | Theorems.hex_a9.hex_30.Thm_Kyprianou_Ch08_StageB_source_stable_completed_model
-- name    : Kyprianou.Ch08.StageB.source_stable_completed_model
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:43:29.994916+00:00
-- url     : https://prove2.me/theorems/a9301661-2668-59d7-a579-70d79093bae2
-- title:
--   Stable source process on the completed probability space
-- statement:
--   The Chapter 8 stable source retains its actual paths, its finite-dimensional Lévy laws, its Laplace marginals and characteristic exponent on completing the measure. This is the Chapter 6 real Lévy process interface on the completed sample space.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_stable_completed_model (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (α : ℝ)
    (hStable : IsLaplaceExponent (SpectrallyNegativeModel.toData P D)
      (fun β : ℝ => β ^ α)) :
    let Pc := P.completion
    IsRealLevyProcess Pc D.X ∧
    (∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ w, Real.exp (β * D.X t w) ∂Pc) = Real.exp ((t : ℝ) * β ^ α)) ∧
    (∀ (t : ℝ≥0) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * D.X t w) : ℂ)) ∂Pc) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * (-Kyprianou.Ch01.levyTripleExponent D.triplet θ))) := by sorry
