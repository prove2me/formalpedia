-- Prove2me | Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
-- name    : Kyprianou.Ch06.WorkerA.positiveRegularityUBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:40:35.554559+00:00
-- url     : https://prove2.me/theorems/4ecd25f5-f23b-5735-a3fa-47c198f82904
-- title:
--   Open positive regularity for unbounded variation
-- statement:
--   A real Levy process with nonzero Gaussian variance or infinite small-jump first absolute moment is regular for the positive open half-line.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6, pp. 142–144.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveRegularityUBV
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hUBV : ¬ (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  sorry
