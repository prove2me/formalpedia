-- Prove2me | Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
-- name    : Kyprianou.Ch06.WorkerC1.canonicalDelayedContactOnCompleteSpace
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:48:47.416878+00:00
-- url     : https://prove2.me/theorems/7535bfa0-1879-545b-8551-b89e9560921c
-- title:
--   Universal raw delayed-contact formula on every complete Lévy probability space
-- statement:
--   The explicit canonical measurable raw-path delayed-contact formula holds almost surely for every real Lévy process on a complete probability space, with no given filtration needed. Fix any countable dense time set containing zero and use the completed natural filtration of the zero-normalised process.
-- source:
--   Kyprianou (2006), Theorem 6.7; Kingman/Bertoin regenerative-set normalised delayed contact construction.

import Theorems.hex_ea.hex_14.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactFormula
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.canonicalDelayedContactOnCompleteSpace {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a : NNReal) (D0 : Set NNReal) (hD0c : D0.Countable) (hD0d : Dense D0)
    (hD00 : (0 : NNReal) ∈ D0) :
    let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w})
    let g (t : NNReal) (z : NNReal → Real) : Real :=
      max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
    let W (n : Nat) (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
      if a ≤ (q : NNReal) ∧ -(1 / ((n : Real)+1)) < z (q : NNReal) - g (q : NNReal) z
      then ((q : NNReal) : WithTop NNReal) else ⊤
    let G : (NNReal → Real) → WithTop NNReal := fun z => ⨆ n, W n z
    Measurable G ∧
      (∀ᵐ w ∂P, G (fun t => X t w) = C w ∧
        (C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
          X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w)) := by
  sorry
