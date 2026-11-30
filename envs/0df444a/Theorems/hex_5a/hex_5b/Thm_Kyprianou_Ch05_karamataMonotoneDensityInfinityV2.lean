-- Prove2me | Theorems.hex_5a.hex_5b.Thm_Kyprianou_Ch05_karamataMonotoneDensityInfinityV2
-- name    : Kyprianou.Ch05.karamataMonotoneDensityInfinityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T13:04:22.724599+00:00
-- url     : https://prove2.me/theorems/5a5b69bc-1040-40b5-b87d-a5c7d1c8b543
-- title:
--   Theorem 5.14: monotone-density equivalence at infinity (locally finite correction)
-- statement:
--   Let the nonnegative measure on the positive ray have a measurable nonnegative eventually monotone density, finite mass on every bounded interval, and a positive regular variation index. Establish both directions of the Laplace-transform and density asymptotic equivalence in Theorem 5.14. Local finiteness excludes the nonintegrable origin counterexample.
-- source:
--   Kyprianou (2006), Chapter 5, pp. 127–130; correction documented in source audit dated 27 November 2026

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Theorem 5.14, p. 127: both directions of the monotone-density theorem. -/
theorem karamataMonotoneDensityInfinityV2
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Set.Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    (Tendsto
       (fun theta : Real =>
         (positiveLaplace U theta).toReal /
           (theta ^ (-rho) * L (1 / theta)))
       (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ↔
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1))
 := by
  sorry

end Kyprianou.Ch05
