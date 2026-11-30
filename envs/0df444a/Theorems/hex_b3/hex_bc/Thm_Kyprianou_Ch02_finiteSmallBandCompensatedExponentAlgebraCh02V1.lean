-- Prove2me | Theorems.hex_b3.hex_bc.Thm_Kyprianou_Ch02_finiteSmallBandCompensatedExponentAlgebraCh02V1
-- name    : Kyprianou.Ch02.finiteSmallBandCompensatedExponentAlgebraCh02V1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T22:23:33.523661+00:00
-- url     : https://prove2.me/theorems/b3bc8735-7581-4715-8abe-dbdd5605b23c
-- title:
--   Finite bounded small-mark region: combine raw Poisson exponent with deterministic compensation
-- statement:
--   Finite bounded small-mark region: combine raw Poisson exponent with deterministic compensation
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.1

import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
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
theorem finiteSmallBandCompensatedExponentAlgebraCh02V1
    (ν : Measure ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hfin : ν B < ⊤) (hsmall : ∀ x ∈ B, |x| < 1)
    (t ξ : ℝ) :
    Complex.exp (((-(t * ∫ x in B, x ∂ν) * ξ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * ∫ x in B,
        (Complex.exp (Complex.I * (((ξ * x : ℝ) : ℂ))) - 1) ∂ν) =
      Complex.exp ((t : ℂ) * ∫ x in B,
        ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν) := by sorry
end Kyprianou.Ch02
