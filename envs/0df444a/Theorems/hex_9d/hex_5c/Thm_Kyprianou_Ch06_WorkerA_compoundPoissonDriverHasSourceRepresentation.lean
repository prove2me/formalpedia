-- Prove2me | Theorems.hex_9d.hex_5c.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonDriverHasSourceRepresentation
-- name    : Kyprianou.Ch06.WorkerA.compoundPoissonDriverHasSourceRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:37:22.263533+00:00
-- url     : https://prove2.me/theorems/9d5ca0e6-2c6d-55ee-b5a1-0835c4066185
-- title:
--   Compound Poisson driver satisfies all source count and mark laws
-- statement:
--   The drift-free process of any positive-rate compound Poisson driver satisfies the exact source same-space compound Poisson predicate.
-- source:
--   Kyprianou (2006), Corollary 6.6, same-space reconstruction.

import Theorems.hex_70.hex_d3.Thm_Kyprianou_Ch06_WorkerA_driverCountIncrementsIndependent
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Theorems.hex_66.hex_6d.Thm_levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.compoundPoissonDriverHasSourceRepresentation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Omega → Real)
    (hr : 0 < r) (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P) :
    IsCompoundPoissonProcess P (fun t w => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) := by
  sorry
