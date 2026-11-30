-- Prove2me | Theorems.hex_bb.hex_ea.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonDriverIsRealLevyProcess
-- name    : Kyprianou.Ch06.WorkerA.compoundPoissonDriverIsRealLevyProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:27:06.57145+00:00
-- url     : https://prove2.me/theorems/bbeaf047-5e94-466d-ae25-106f43fad751
-- title:
--   Compound Poisson driver defines a real Lévy process
-- statement:
--   The drift-free process constructed from a positive-rate compound Poisson driver satisfies the exact Chapter 6 real Lévy process predicate.
-- source:
--   Kyprianou (2006), Corollary 6.6; reuse of Chapter 1.

import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Theorems.hex_fe.hex_02.Thm_Kyprianou_Ch01_aggregateClaims_hasIndependentIncrements
import Theorems.hex_40.hex_b5.Thm_Kyprianou_Ch01_compoundPoissonOfMeasurableSequences
import Theorems.hex_74.hex_d4.Thm_ProbabilityTheory_compoundPoisson_ae_isCadlag
import Theorems.hex_9c.hex_0e.Thm_isCadlag_comp_nnrealCoe
import Theorems.hex_fe.hex_4c.Thm_AvramDividend_Classical_avram_a06_compoundPoissonStartsZeroAE_public
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.compoundPoissonDriverIsRealLevyProcess {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Omega → Real)
    (hr : 0 < r) (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P) :
    IsRealLevyProcess P (fun t w => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) := by
  sorry
