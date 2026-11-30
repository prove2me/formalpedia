-- Prove2me | Theorems.hex_a3.hex_a3.Thm_Kyprianou_Ch06_WorkerA_driverChronologicalPathSelectors
-- name    : Kyprianou.Ch06.WorkerA.driverChronologicalPathSelectors
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:31:11.752127+00:00
-- url     : https://prove2.me/theorems/a3a3462c-3e5d-5d02-97a8-5b632c8f12ec
-- title:
--   Measurable chronological arrival and mark selectors for nonzero-mark compound Poisson paths
-- statement:
--   Measurable chronological arrival and mark selectors for nonzero-mark compound Poisson paths.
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

theorem Kyprianou.Ch06.WorkerA.driverChronologicalPathSelectors
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real) (hr : 0 < r)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hF : F {0} = 0) :
    ∃ (A : Nat → (NNReal → Real) → NNReal)
      (M : Nat → (NNReal → Real) → Real),
      (∀ k, Measurable (A k)) ∧ (∀ k, Measurable (M k)) ∧
      ∀ᵐ w ∂Q, ∀ k,
        A k (fun t : NNReal => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) =
          (LevyFoundations.arrival tau k w).toNNReal ∧
        M k (fun t : NNReal => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) =
          Y k w := by
  sorry
