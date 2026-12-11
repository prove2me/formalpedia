-- Prove2me | Theorems.hex_5c.hex_f7.Thm_Kyprianou_smallJumpLimitCadlagCorrected_clean
-- name    : Kyprianou.smallJumpLimitCadlagCorrected_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:34:03.479497+00:00
-- url     : https://prove2.me/theorems/5cf75d7b-00d5-5992-b79f-e224eefc71d7
-- title:
--   Kyprianou.smallJumpLimitCadlagCorrected (clean re-publication)
-- statement:
--   The compensated small-jump martingales converge uniformly almost surely on every finite horizon along a horizon-dependent deterministic subsequence to a càdlàg square-integrable Lévy martingale with at most countably many jumps.
--   Corrected source-faithful assumptions and pathwise filtration.
-- source:
--   A. E. Kyprianou (2006), Chapter 2, pp. 33–66 -- clean re-publication of Kyprianou.smallJumpLimitCadlagCorrected (original proof by WillR, submission 0de83211-d4a6-4571-b512-bc047caf2212); the historical rows that carried the four false-as-typed children are not reproduced.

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

namespace Kyprianou
theorem smallJumpLimitCadlagCorrected_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure) :
    ∃ (M : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      ProbabilityTheory.IsLevyProcess M P ∧
      Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ ∧
      MeasureTheory.Martingale M ℱ P ∧
      (∀ t, MemLp (M t) 2 P) ∧
      (∀ᵐ ω ∂P,
        (∀ t : ℝ≥0,
          ContinuousWithinAt (fun s => M s ω) (Set.Ici t) t) ∧
        ∀ t : ℝ≥0, 0 < t →
          ∃ l : ℝ,
            Tendsto (fun s => M s ω)
              (nhdsWithin t (Set.Iio t)) (nhds l)) ∧
      (∀ᵐ ω ∂P,
        Set.Countable {t : ℝ≥0 |
          ¬ ContinuousAt (fun s => M s ω) t}) ∧
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ)
      := by sorry
end Kyprianou
