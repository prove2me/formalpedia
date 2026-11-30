-- Prove2me | Theorems.hex_54.hex_7b.Thm_Kyprianou_Ch06_WorkerC_nonpositiveLevyAntitone
-- name    : Kyprianou.Ch06.WorkerC.nonpositiveLevyAntitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:45:12.976252+00:00
-- url     : https://prove2.me/theorems/547ba9e1-4843-590d-b015-238106a1d256
-- title:
--   Nonpositive Lévy marginals force nonincreasing sample paths
-- statement:
--   If all deterministic marginals of a real Lévy process are almost surely nonpositive, the sample paths are almost surely nonincreasing.
-- source:
--   Kyprianou (2006), Theorem 6.10, nonpositive process case.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Nonpositive Lévy marginals force nonincreasing paths. -/

theorem Kyprianou.Ch06.WorkerC.nonpositiveLevyAntitone {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hNonpos : ∀ t : NNReal, P {w | 0 < X t w} = 0) :
    ∀ᵐ w ∂P, Antitone (fun t => X t w) := by
  sorry
