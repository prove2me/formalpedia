-- Prove2me | Theorems.hex_bc.hex_1f.Thm_markedKilledLadderRegenerationFromIntrinsicContactPrefixV1
-- name    : markedKilledLadderRegenerationFromIntrinsicContactPrefixV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:07:13.874414+00:00
-- url     : https://prove2.me/theorems/bc1f65f1-ba94-589d-9596-b8c549995917
-- title:
--   Marked killed ladder regeneration from the chronological contact prefix
-- statement:
--   On a complete probability space, a Lévy process with an independently exponential marked maximum clock has a regenerative killed time-height ladder whenever its chronological contact prefix satisfies the intrinsic killed regeneration law. No adaptation to a prescribed physical-time filtration is needed.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, marked ladder regeneration

import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_4f.hex_ca.Thm_Kyprianou_Ch06_WorkerC_exponentialMarkedRenewalCount
import Theorems.hex_4a.hex_3c.Thm_Kyprianou_Ch06_WorkerC_scaledRenewalCountPastFactor
import Theorems.hex_44.hex_22.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationFiltration
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem markedKilledLadderRegenerationFromIntrinsicContactPrefixV1 {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (hPrefix :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}) :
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
            P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by sorry
