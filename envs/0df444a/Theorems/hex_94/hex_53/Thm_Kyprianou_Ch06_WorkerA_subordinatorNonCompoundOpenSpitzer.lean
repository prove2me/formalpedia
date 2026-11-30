-- Prove2me | Theorems.hex_94.hex_53.Thm_Kyprianou_Ch06_WorkerA_subordinatorNonCompoundOpenSpitzer
-- name    : Kyprianou.Ch06.WorkerA.subordinatorNonCompoundOpenSpitzer
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:44:46.621325+00:00
-- url     : https://prove2.me/theorems/9453c353-5137-5dd1-89de-2b91f929627d
-- title:
--   Open Spitzer criterion in the subordinator case
-- statement:
--   A non-compound-Poisson subordinator is immediately positive and its positive occupation integral diverges.
-- source:
--   Kyprianou (2006), Theorem 6.5, pp. 142–144.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.subordinatorNonCompoundOpenSpitzer
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hSubordinator : Kyprianou.Ch06.IsSubordinatorProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) ∧ Kyprianou.Ch06.PositiveOccupationDiverges P X := by
  sorry
