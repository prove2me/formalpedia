-- Prove2me | Theorems.hex_64.hex_91.Thm_Kyprianou_Ch06_WorkerA_bertInfiniteRatioOccupationDiverges
-- name    : Kyprianou.Ch06.WorkerA.bertInfiniteRatioOccupationDiverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:48:20.12792+00:00
-- url     : https://prove2.me/theorems/64911949-1a79-56f1-8ef4-2daff1a353b6
-- title:
--   Infinite Bertoin ratio gives divergent positive occupation
-- statement:
--   Infinite Bertoin ratio gives divergent positive occupation for the exact non-compound zero-physical-drift bounded-variation Lévy triplet of the parent.
-- source:
--   Maller (2018), Theorem 2.1 specialised to f=1; Kyprianou (2006), Theorem 6.5(iii).

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertInfiniteRatioOccupationDiverges
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) 
    (hRatio : (∫⁻ x in Set.Ioo (0 : Real) 1,
          (ENNReal.ofReal x) /
            (∫⁻ y in Set.Ioo (0 : Real) x,
              nu (Set.Iio (-y)) ∂volume) ∂nu) = ⊤) :
    Kyprianou.Ch06.PositiveOccupationDiverges P X := by
  sorry
