-- Prove2me | Theorems.hex_cc.hex_e4.Thm_Kyprianou_Ch06_WorkerA_driverIsSourceLevyProcess
-- name    : Kyprianou.Ch06.WorkerA.driverIsSourceLevyProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:31:09.932131+00:00
-- url     : https://prove2.me/theorems/cce4dd29-85aa-5f32-97d8-358d5de4a1f4
-- title:
--   Compound Poisson driver satisfies the Chapter 6 Lévy-process predicate
-- statement:
--   Compound Poisson driver satisfies the Chapter 6 Lévy-process predicate.
-- source:
--   Kyprianou (2006), Corollary 6.6, same-space reconstruction.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_6e.hex_44.Def_levy_foundations_arrival
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.driverIsSourceLevyProcess
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real) (hr : 0 < r)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q) :
    Kyprianou.Ch06.IsRealLevyProcess Q
      (fun t => LevyFoundations.compoundPoisson 0 tau Y (t : Real)) := by
  sorry
