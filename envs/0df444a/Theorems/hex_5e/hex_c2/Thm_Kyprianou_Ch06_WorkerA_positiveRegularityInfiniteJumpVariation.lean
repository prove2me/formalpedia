-- Prove2me | Theorems.hex_5e.hex_c2.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityInfiniteJumpVariation
-- name    : Kyprianou.Ch06.WorkerA.positiveRegularityInfiniteJumpVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:52:03.992793+00:00
-- url     : https://prove2.me/theorems/5ec2f43a-478e-5957-b2bb-c193eb9a3684
-- title:
--   Zero Gaussian variance and infinite small-jump variation imply positive regularity
-- statement:
--   Zero Gaussian variance and infinite small-jump variation imply positive regularity.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveRegularityInfiniteJumpVariation
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hGaussian : sigma2 = 0)
    (hInfinite : (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) = ⊤) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  sorry
