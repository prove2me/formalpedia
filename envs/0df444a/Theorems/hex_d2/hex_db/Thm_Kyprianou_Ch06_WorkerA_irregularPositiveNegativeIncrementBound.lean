-- Prove2me | Theorems.hex_d2.hex_db.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveNegativeIncrementBound
-- name    : Kyprianou.Ch06.WorkerA.irregularPositiveNegativeIncrementBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:53:26.714133+00:00
-- url     : https://prove2.me/theorems/d2dbf54b-1f77-502f-a386-b8caa58a8af5
-- title:
--   Positive irregularity bounds the small-time truncated negative first moment
-- statement:
--   The finite-grid running-minimum argument bounds the truncated negative increment moment linearly in time.
-- source:
--   Kyprianou (2006), Theorem 6.5, alternative finite-grid proof of the unbounded-variation direction.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Topology Set

theorem Kyprianou.Ch06.WorkerA.irregularPositiveNegativeIncrementBound
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hirr : ¬ Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0)) :
    ∃ (C : Real) (δ : NNReal), 0 ≤ C ∧ 0 < δ ∧
      ∀ t : NNReal, 0 < t → t < δ →
        (∫ w, min 1 (max 0 (-X t w)) ∂P) ≤ C * (t : Real) := by
  sorry
