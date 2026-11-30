-- Prove2me | Theorems.hex_78.hex_04.Thm_Kyprianou_Ch05_karamataTauberianZeroV2
-- name    : Kyprianou.Ch05.karamataTauberianZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T13:04:16.916477+00:00
-- url     : https://prove2.me/theorems/780421f7-a432-45cc-8bde-45071e92671f
-- title:
--   Corollary 5.15: Karamata equivalences at zero (finite transform correction)
-- statement:
--   For a nonnegative measure supported on the positive ray, assume its Laplace transform is finite at some strictly positive rate. Establish the cumulative asymptotic equivalence at the zero endpoint for nonnegative regular variation index, and the density equivalence for positive index and a measurable nonnegative density monotone near zero. This excludes the superexponential-tail counterexample.
-- source:
--   Kyprianou (2006), Chapter 5, pp. 127–130; correction documented in source audit dated 27 November 2026

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Corollary 5.15, p. 127: both Karamata results at the zero endpoint. -/
theorem karamataTauberianZeroV2
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L)
    (hRho : 0 ≤ rho)
    (hSupport : U (Set.Iio (0 : Real)) = 0)
    (hFiniteLaplace : ∃ s : Real, 0 < s ∧ positiveLaplace U s < ⊤) :
    ((Tendsto
        (fun theta : Real =>
          (positiveLaplace U theta).toReal /
            (theta ^ (-rho) * L (1 / theta)))
        atTop (nhds 1)) ↔
     (Tendsto
        (fun x : Real =>
          (cumulativePotential U x).toReal /
            (x ^ rho * L x / Real.Gamma (1 + rho)))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))) ∧
    (0 < rho →
      ∀ (u : Real → Real),
        U = ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
          (fun x : Real => ENNReal.ofReal (u x)) →
        Measurable u →
        (∀ x : Real, 0 ≤ x → 0 ≤ u x) →
        UltimatelyMonotoneAtZero u →
        ((Tendsto
           (fun theta : Real =>
             (positiveLaplace U theta).toReal /
               (theta ^ (-rho) * L (1 / theta)))
           atTop (nhds 1)) ↔
         (Tendsto
           (fun x : Real =>
             u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
           (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))))
 := by
  sorry

end Kyprianou.Ch05
