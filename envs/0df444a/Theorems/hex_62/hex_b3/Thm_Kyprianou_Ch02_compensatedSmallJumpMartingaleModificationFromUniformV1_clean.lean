-- Prove2me | Theorems.hex_62.hex_b3.Thm_Kyprianou_Ch02_compensatedSmallJumpMartingaleModificationFromUniformV1_clean
-- name    : Kyprianou.Ch02.compensatedSmallJumpMartingaleModificationFromUniformV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:30:20.798605+00:00
-- url     : https://prove2.me/theorems/62b31d12-b9aa-53ef-a7b6-32c7afafdded
-- title:
--   Kyprianou.Ch02.compensatedSmallJumpMartingaleModificationFromUniformV1 (clean re-publication)
-- statement:
--   Given a completed Poisson natural filtration and an arbitrary M0 that is an almost-sure uniform limit of compensated small-jump bands on compact time intervals, construct a version M which is an adapted true martingale, has finite second moment at every time, and agrees with M0 simultaneously for all nonnegative times outside a single probability-zero set. The requirement to choose a measurable representative is essential, as the naive assertion that M0 itself is a martingale has a Prove2Me counterexample. Use the proved finite-band L2 martingale theorem in the same filtration, uniform second-moment bounds, L1 convergence, conditional-expectation continuity, and measurable versions of the pointwise limit to establish the result.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.10, compensated small-jump martingale L2 limit and regular version. -- clean re-publication of Kyprianou.Ch02.compensatedSmallJumpMartingaleModificationFromUniformV1 (original proof by WillR, submission ebf6a25d-326c-496c-bb96-b7cc2e06f9e0); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem compensatedSmallJumpMartingaleModificationFromUniformV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M₀ : ℝ≥0 → Ω → ℝ)
    (hzero : M₀ 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M₀ t ω| < δ)
  ) :
    ∃ (M : ℝ≥0 → Ω → ℝ),
      (M 0 = fun _ => 0) ∧
      MeasureTheory.Martingale M ℱ P ∧
      (∀ t, MemLp (M t) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = M₀ t ω)
    := by sorry
end Kyprianou.Ch02
