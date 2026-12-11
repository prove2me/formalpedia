-- Prove2me | Theorems.hex_c1.hex_a3.Thm_Kyprianou_compensatedBandIsL2MartingaleCorrected_clean
-- name    : Kyprianou.compensatedBandIsL2MartingaleCorrected_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:14:33.089897+00:00
-- url     : https://prove2.me/theorems/c1a35710-4cea-5c70-b079-7725e95f212f
-- title:
--   Kyprianou.compensatedBandIsL2MartingaleCorrected (clean re-publication)
-- statement:
--   The finite-band compensated Poisson process is an L² martingale in an appropriate filtration, for each 0<ε<1.
--   Corrected source-faithful assumptions and pathwise filtration.
-- source:
--   A. E. Kyprianou (2006), Chapter 2, pp. 33–66 -- clean re-publication of Kyprianou.compensatedBandIsL2MartingaleCorrected (original proof by WillR, submission 1514c037-25c1-450e-a39b-ab91ff09b777); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
theorem compensatedBandIsL2MartingaleCorrected_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ ∧
      MeasureTheory.Martingale
        (compensatedSmallJumpBand P levyMeasure N ε) ℱ P ∧
      ∀ t : ℝ≥0,
        MemLp (compensatedSmallJumpBand P levyMeasure N ε t) 2 P
      := by sorry
end Kyprianou
