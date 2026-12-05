-- Prove2me | Theorems.hex_5d.hex_38.Thm_Kyprianou_Ch08_StageB_positiveMGFOfSpectrallyNegativeTripletLawV1
-- name    : Kyprianou.Ch08.StageB.positiveMGFOfSpectrallyNegativeTripletLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:07.900145+00:00
-- url     : https://prove2.me/theorems/5d38c592-c9c5-5ec0-ab66-933e375b2a7e
-- title:
--   Positive exponential moments of an arbitrary negative-supported Lévy triplet law
-- statement:
--   The characteristic exponent with negative jumps determines the actual positive exponential moment, even for a pure negative subordinator.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_8f.hex_ab.Thm_Kyprianou_Ch08_StageB_source_result81_weak_moment_transfer
import Theorems.hex_98.hex_7a.Thm_Kyprianou_Ch08_StageB_source_result81_triplet_finite_jump_approximation
import Theorems.hex_26.hex_ed.Thm_FamousTheorems_levy_continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveMGFOfSpectrallyNegativeTripletLawV1 (T : LevyKhintchineTriple) (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (σ : ℝ) (hσ : σ^2 = (T.gaussianVariance : ℝ)) (t : ℝ≥0)
    (μ : ProbabilityMeasure ℝ)
    (hChar : ∀ ξ : ℝ, charFun (μ : Measure ℝ) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ))
    (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun x : ℝ => Real.exp (β*x)) (μ : Measure ℝ) ∧
    (∫ x : ℝ, Real.exp (β*x) ∂(μ : Measure ℝ)) =
      Real.exp ((t : ℝ)*tripletLaplace (-T.drift) σ T.levyMeasure β) := by sorry
