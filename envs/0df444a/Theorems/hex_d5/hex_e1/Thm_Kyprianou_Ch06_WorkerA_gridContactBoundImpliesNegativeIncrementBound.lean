-- Prove2me | Theorems.hex_d5.hex_e1.Thm_Kyprianou_Ch06_WorkerA_gridContactBoundImpliesNegativeIncrementBound
-- name    : Kyprianou.Ch06.WorkerA.gridContactBoundImpliesNegativeIncrementBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T01:02:27.976239+00:00
-- url     : https://prove2.me/theorems/d5e1e4ca-3ef0-54db-91df-2ff0fed3036b
-- title:
--   A uniform grid-minimum contact probability bounds negative increments
-- statement:
--   A uniform grid-minimum contact probability bounds negative increments
-- source:
--   Kyprianou (2006), Theorem 6.5, alternative finite-grid proof.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Topology Set

theorem Kyprianou.Ch06.WorkerA.gridContactBoundImpliesNegativeIncrementBound
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (T : NNReal) (R p : Real) (hT : 0 < T) (hR : 0 ≤ R) (hp : 0 < p)
    (hc : ∀ (h : NNReal) (i : Nat), (i : NNReal) * h ≤ T →
        p ≤ (P {w | (∀ j : Nat, j ≤ i → X ((i : NNReal)*h) w ≤ X ((j : NNReal)*h) w) ∧
          -R ≤ X ((i : NNReal)*h) w}).toReal) :
    ∃ (C : Real) (δ : NNReal), 0 ≤ C ∧ 0 < δ ∧
      ∀ t : NNReal, 0 < t → t < δ →
        (∫ w, min 1 (max 0 (-X t w)) ∂P) ≤ C * (t : Real) := by
  sorry
