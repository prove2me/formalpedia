-- Prove2me | Theorems.hex_7b.hex_49.Thm_Kyprianou_Ch06_WorkerA_bvZeroDriftBertoinCriterion
-- name    : Kyprianou.Ch06.WorkerA.bvZeroDriftBertoinCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:44:41.137144+00:00
-- url     : https://prove2.me/theorems/7b49dbba-66e1-5dec-8883-9c2fbaddad15
-- title:
--   Zero physical drift bounded-variation regularity ratio criterion
-- statement:
--   For a non-compound-Poisson BV real Levy process with zero physical drift, open positive regularity is equivalent to divergence of the integral of positive jump sizes divided by the integrated negative Levy tail.
-- source:
--   Kyprianou (2006), Theorem 6.5, pp. 142–144.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bvZeroDriftBertoinCriterion
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) ↔
    (∫⁻ x in Set.Ioo (0 : Real) 1,
          (ENNReal.ofReal x) /
            (∫⁻ y in Set.Ioo (0 : Real) x,
              nu (Set.Iio (-y)) ∂volume) ∂nu) = ⊤ := by
  sorry
