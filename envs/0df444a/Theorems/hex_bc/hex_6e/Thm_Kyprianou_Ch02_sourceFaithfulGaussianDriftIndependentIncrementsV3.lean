-- Prove2me | Theorems.hex_bc.hex_6e.Thm_Kyprianou_Ch02_sourceFaithfulGaussianDriftIndependentIncrementsV3
-- name    : Kyprianou.Ch02.sourceFaithfulGaussianDriftIndependentIncrementsV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T22:08:56.777766+00:00
-- url     : https://prove2.me/theorems/bc6ea59c-d44b-456d-b79d-21c00a921abe
-- title:
--   Apply the proved KLS Brownian finite partition independence bridge, then apply the deterministic affine transformation to each increment, using the actual lag of its partition interval.
-- statement:
--   Apply the proved KLS Brownian finite partition independence bridge, then apply the deterministic affine transformation to each increment, using the actual lag of its partition interval.
-- source:
--   Kyprianou (2006), Theorem 2.1, Gaussian component.

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem sourceFaithfulGaussianDriftIndependentIncrementsV3
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (σ : ℝ≥0)
    (B : LevyStochCalc.Brownian.BrownianMotion P) :
    ProbabilityTheory.HasIndependentIncrements
      (fun (t : ℝ≥0) (ω : Ω) =>
        (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ)) P := by sorry
end Kyprianou.Ch02
