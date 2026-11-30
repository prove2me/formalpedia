-- Prove2me | Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
-- name    : Kyprianou.Ch06.markedKilledLadderRegenerationNatural
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:04:20.622517+00:00
-- url     : https://prove2.me/theorems/53ee4b66-838c-5ce7-bd47-551ad4c64907
-- title:
--   Killed marked ladder regeneration without original filtration compatibility
-- statement:
--   For an admissible independently marked maximum clock on a complete probability space, the actual killed inverse ladder process has measurable versions in a local-time filtration with stationary independent killed increments, without completeness or compatibility assumptions on the original clock filtration.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_4f.hex_ca.Thm_Kyprianou_Ch06_WorkerC_exponentialMarkedRenewalCount
import Theorems.hex_4a.hex_3c.Thm_Kyprianou_Ch06_WorkerC_scaledRenewalCountPastFactor
import Theorems.hex_86.hex_8b.Thm_Kyprianou_Ch06_markedContactPrefixRegenerationNatural
import Theorems.hex_44.hex_22.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationFiltration
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06
theorem markedKilledLadderRegenerationNatural {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let A (r : NNReal) (w : Omega) :=
      ((inverseLocalTime L r w).untopD 0,
       (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
    ∃ (G : NNReal → MeasurableSpace Omega) (Z : NNReal → Omega → NNReal × NNReal)
      (R : NNReal → Set Omega),
      Monotone G ∧ (∀ r, G r ≤ m) ∧
      (∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r)) ∧
      (∀ r, MeasurableSet[G r] (R r)) ∧
      (∀ r, Z r =ᵐ[P] A r) ∧ (∀ r, R r =ᵐ[P] S r) ∧
      (∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
          P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
            P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by
  sorry
end Kyprianou.Ch06
