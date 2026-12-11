-- Prove2me | Theorems.hex_6f.hex_61.Thm_Kyprianou_Ch02_compensatedSmallJumpUniformLimitExistsV1_clean
-- name    : Kyprianou.Ch02.compensatedSmallJumpUniformLimitExistsV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:31:34.74987+00:00
-- url     : https://prove2.me/theorems/6f61af5d-664f-51e0-8013-546b6e9c9f2d
-- title:
--   Kyprianou.Ch02.compensatedSmallJumpUniformLimitExistsV1 (clean re-publication)
-- statement:
--   Construct a version M with M(0)=0 pointwise and uniformly almost-sure finite-horizon deterministic truncation subsequences. Establish the limit from Lévy measure square integrability, compensated Poisson isometry, Doob maximal control and a summable-subsequence Borel-Cantelli argument.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.10, stochastic construction -- clean re-publication of Kyprianou.Ch02.compensatedSmallJumpUniformLimitExistsV1 (original proof by pageman, submission de57412b-1441-4d66-a7dd-b26eba6931d1); the historical rows that carried the four false-as-typed children are not reproduced.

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
theorem compensatedSmallJumpUniformLimitExistsV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure) :
    ∃ (M : ℝ≥0 → Ω → ℝ),
      (M 0 = fun _ => 0) ∧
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
end Kyprianou.Ch02
