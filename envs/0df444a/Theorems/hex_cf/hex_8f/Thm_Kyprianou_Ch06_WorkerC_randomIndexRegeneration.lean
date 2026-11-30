-- Prove2me | Theorems.hex_cf.hex_8f.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegeneration
-- name    : Kyprianou.Ch06.WorkerC.randomIndexRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:01:17.417825+00:00
-- url     : https://prove2.me/theorems/cf8f427b-d132-513c-8fee-ebb5c0e91af6
-- title:
--   Killed regeneration at random renewal indices
-- statement:
--   Given independent renewal counts and chronological contact coordinates, the killed random-index increment regenerates from the entire observed count history and the padded prefix of reached contact coordinates.
-- source:
--   Kyprianou, Chapter 6, marked ladder clock regeneration

import Theorems.hex_9c.hex_ea.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationStratum
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Summing over the present renewal count and its future increment gives
killed regeneration from the observed count history and padded contact prefix. -/

theorem Kyprianou.Ch06.WorkerC.randomIndexRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (N : NNReal → Omega → Nat)
    (T : Nat → Omega → WithTop NNReal) (Y : Nat → Omega → NNReal × NNReal)
    (hN : ∀ r, Measurable (N r)) (hT : ∀ j, Measurable (T j))
    (hY : ∀ j, Measurable (Y j))
    (hI : IndepFun (fun w r => N r w) (fun w j => (T j w,Y j w)) P)
    (hMono : ∀ w, Monotone (fun r => N r w))
    (s t : NNReal) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B)
    (hStat : ∀ k, P {w | N (s+t) w-N s w = k} = P {w | N t w = k})
    (hCount : ∀ k (H : Set (Iic s → Nat)), MeasurableSet H →
      P {w | (fun r : Iic s => N r.1 w) ∈ H ∧ N (s+t) w-N s w = k} =
        P {w | (fun r : Iic s => N r.1 w) ∈ H} * P {w | N (s+t) w-N s w = k})
    (hContact : ∀ n k (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))), MeasurableSet D →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D ∧
        Y (n+k) w-Y n w ∈ B} =
        P {w | T n w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D} *
          P {w | T k w ≠ ⊤ ∧ Y k w ∈ B})
    (A : Set ((Iic s → Nat) × (Nat → WithTop NNReal × (NNReal × NNReal))))
    (hA : MeasurableSet A) :
    let obs (w : Omega) :=
      ((fun r : Iic s => N r.1 w),
        fun j : Nat => if j ≤ N s w then (T j w,Y j w) else (⊤,0))
    P {w | T (N (s+t) w) w ≠ ⊤ ∧
      Y (N (s+t) w) w-Y (N s w) w ∈ B ∧ obs w ∈ A} =
      P {w | T (N s w) w ≠ ⊤ ∧ obs w ∈ A} *
        P {w | T (N t w) w ≠ ⊤ ∧ Y (N t w) w ∈ B} := by
  sorry
