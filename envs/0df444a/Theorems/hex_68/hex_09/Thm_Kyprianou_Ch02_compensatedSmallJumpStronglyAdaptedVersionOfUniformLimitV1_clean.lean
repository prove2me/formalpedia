-- Prove2me | Theorems.hex_68.hex_09.Thm_Kyprianou_Ch02_compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean
-- name    : Kyprianou.Ch02.compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:26:02.568372+00:00
-- url     : https://prove2.me/theorems/68092caa-5898-55a7-8f71-4194257d349e
-- title:
--   Kyprianou.Ch02.compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1 (clean re-publication)
-- statement:
--   Given an arbitrary almost-surely locally uniform limit M0 of KLS finite-band compensated Poisson processes, construct a version M which starts at zero, is strongly adapted to the completed natural Poisson filtration, and equals M0 for all times simultaneously outside one P-null event. Construct a version measurable with respect to past-count evaluations by a countable-time, measurable convergence set and an adapted pointwise limit selection, using the completed filtration to repair exceptional sets. This source-faithful helper isolates exactly the measurable-representative issue behind the Disproved older generic L2 martingale theorem.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.10, measurable càdlàg modification of compensated small-jump limit. -- clean re-publication of Kyprianou.Ch02.compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1 (original proof by pageman, submission 7533c5d1-8e96-4fc5-89a0-88e36efbd157); the historical rows that carried the four false-as-typed children are not reproduced.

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
theorem compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean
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
      MeasureTheory.StronglyAdapted ℱ M ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = M₀ t ω)
    := by sorry
end Kyprianou.Ch02
