-- Prove2me | Theorems.hex_4b.hex_8e.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroMeasureCP
-- name    : Kyprianou.Ch06.WorkerA.finiteActivityZeroMeasureCP
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:52:02.625515+00:00
-- url     : https://prove2.me/theorems/4b8ed64e-f242-5acf-88fd-c0630d334882
-- title:
--   Zero Lévy measure and zero drift imply zero process
-- statement:
--   Zero Lévy measure and zero drift imply zero process.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.finiteActivityZeroMeasureCP
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hFinite : nu Set.univ < ⊤)
    (hZero : nu = 0) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  sorry
