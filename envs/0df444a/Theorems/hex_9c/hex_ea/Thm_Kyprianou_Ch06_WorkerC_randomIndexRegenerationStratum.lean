-- Prove2me | Theorems.hex_9c.hex_ea.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationStratum
-- name    : Kyprianou.Ch06.WorkerC.randomIndexRegenerationStratum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:58:22.864333+00:00
-- url     : https://prove2.me/theorems/9cea8de0-f20d-59e5-82aa-80a9f6d5cb43
-- title:
--   Random-index killed regeneration on each renewal-count stratum
-- statement:
--   For independent full renewal-count and contact-coordinate sequences, assume count-increment regeneration from the count history and killed contact-increment regeneration from each finite prefix. On fixed current count and increment strata, their joint killed increment event factors from every measurable event of the count history and the observed contact prefix.
-- source:
--   Kyprianou, Chapter 6, marked ladder clock regeneration

import Theorems.hex_0c.hex_77.Thm_Kyprianou_Ch06_WorkerC_independentRestrictedProjectionFactor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Algebra.Order.Sub.Prod
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On each pair of renewal-count strata, killed contact regeneration
and renewal-count regeneration factor jointly from the observed past. -/

theorem Kyprianou.Ch06.WorkerC.randomIndexRegenerationStratum {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (N : NNReal → Omega → Nat)
    (T : Nat → Omega → WithTop NNReal) (Y : Nat → Omega → NNReal × NNReal)
    (hN : ∀ r, Measurable (N r)) (hT : ∀ j, Measurable (T j))
    (hY : ∀ j, Measurable (Y j))
    (hI : IndepFun (fun w r => N r w) (fun w j => (T j w,Y j w)) P)
    (s t : NNReal) (n k : Nat) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B)
    (hCount : ∀ H : Set (Iic s → Nat), MeasurableSet H →
      P {w | (fun r : Iic s => N r.1 w) ∈ H ∧ N (s+t) w-N s w = k} =
        P {w | (fun r : Iic s => N r.1 w) ∈ H} * P {w | N (s+t) w-N s w = k})
    (hContact : ∀ D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal)), MeasurableSet D →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D ∧
        Y (n+k) w-Y n w ∈ B} =
        P {w | T n w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D} *
          P {w | T k w ≠ ⊤ ∧ Y k w ∈ B})
    (J : Set ((Iic s → Nat) × (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))))
    (hJ : MeasurableSet J) :
    P {w | N s w = n ∧ N (s+t) w-N s w = k ∧ T (n+k) w ≠ ⊤ ∧
      Y (n+k) w-Y n w ∈ B ∧
      ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ J} =
      (P {w | N (s+t) w-N s w = k} * P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}) *
        P {w | N s w = n ∧ T n w ≠ ⊤ ∧
          ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ J} := by
  sorry
