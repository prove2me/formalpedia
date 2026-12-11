-- Prove2me | Theorems.hex_68.hex_f6.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitStrongAdaptedVersionV1_clean
-- name    : Kyprianou.Ch02.compensatedSmallJumpLimitStrongAdaptedVersionV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:28:16.828696+00:00
-- url     : https://prove2.me/theorems/68f603f6-e32b-54fa-997f-c8a70976e725
-- title:
--   Kyprianou.Ch02.compensatedSmallJumpLimitStrongAdaptedVersionV1 (clean re-publication)
-- statement:
--   Recover a strongly adapted representative from the original common almost-sure uniform-on-compacts limit, equal to that limit at every time on one common full-measure event. The original transfer lemma was disproved because an arbitrary a.s. modification may be nonmeasurable. This statement explicitly constructs a measurable version before claiming any martingale property.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.10, measurable martingale version correction -- clean re-publication of Kyprianou.Ch02.compensatedSmallJumpLimitStrongAdaptedVersionV1 (original proof by pageman, submission fd6967e8-1e07-4eb6-a50c-7b24cd5b5d6d); the historical rows that carried the four false-as-typed children are not reproduced.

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
theorem compensatedSmallJumpLimitStrongAdaptedVersionV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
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
                    M t ω| < δ)) :
    ∃ (M' : ℝ≥0 → Ω → ℝ),
      (M' 0 = fun _ => 0) ∧
      MeasureTheory.StronglyAdapted ℱ M' ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, M' t ω = M t ω) ∧
            ∀ T : ℝ≥0, 0 < T →
              ∃ ε : ℕ → ℝ,
                StrictAnti ε ∧
                (∀ n, 0 < ε n ∧ ε n < 1) ∧
                Tendsto ε Filter.atTop (nhds 0) ∧
                (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
                  ∃ n₀ : ℕ, ∀ n ≥ n₀,
                    ∀ t : ℝ≥0, t ≤ T →
                      |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                          M' t ω| < δ)
    := by sorry
end Kyprianou.Ch02
