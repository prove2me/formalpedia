-- Prove2me | Theorems.hex_83.hex_30.Thm_Kyprianou_Ch06_WorkerA_gaussianPositiveMarginalMass
-- name    : Kyprianou.Ch06.WorkerA.gaussianPositiveMarginalMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:06:34.70992+00:00
-- url     : https://prove2.me/theorems/8330eb13-4405-5341-ae4b-1726b551a3e1
-- title:
--   Gaussian component gives uniform positive marginal mass near zero
-- statement:
--   A real Lévy process with positive Gaussian variance has strictly positive marginal probability bounded away from zero along reciprocal integer times.
-- source:
--   Kyprianou (2006), Theorem 6.5, Gaussian branch.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.gaussianPositiveMarginalMass
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hGaussian : 0 < sigma2) :
    ∃ p : Real, 0 < p ∧ ∃ N : Nat, ∀ n ≥ N,
      p ≤ P.real {w | 0 < X (1 / ((n : NNReal) + 1)) w} := by
  sorry
