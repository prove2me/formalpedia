-- Prove2me | Theorems.hex_79.hex_05.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalIncrementLaws
-- name    : Kyprianou.Ch06.WorkerC.normalisedSurvivalIncrementLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:20:49.368475+00:00
-- url     : https://prove2.me/theorems/79055568-897b-4d63-83a4-c21086f34ac7
-- title:
--   Stationary independent increments of normalised survival law
-- statement:
--   The bounded-horizon normalised survival law transfers stationary and independent increments to the raw coordinate law, under killed increment regeneration. No simultaneous path event is asserted on the raw product.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_ef.hex_dd.Thm_Kyprianou_Ch06_WorkerC_finiteLadderIncrementsFromStoppedRegeneration
import Mathlib.Probability.Process.FiniteDimensionalLaws
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The normalised survival law has stationary independent increments on
the coordinate product; this statement asserts no raw-product path regularity. -/

theorem Kyprianou.Ch06.WorkerC.normalisedSurvivalIncrementLaws {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (Y : NNReal → Omega → NNReal × NNReal) (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (hS : ∀ t, @MeasurableSet Omega (F t) (S t))
    (hAnti : Antitone S) (hPos : ∀ t, P (S t) ≠ 0)
    (hReg : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B))
    (Q : Measure (NNReal → NNReal × NNReal)) [IsProbabilityMeasure Q]
    (h0 : ∀ᵐ w ∂P, Y 0 w = (0,0))
    (hLaw : ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
      ((P (S H))⁻¹ • P.restrict (S H)).map (fun w t => Y (min t H) w)) :
    (∀ s t : NNReal, Q.map (fun z => z (s+t) - z s) = Q.map (fun z => z t)) ∧
    (∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ A : Fin k → Set (NNReal × NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, z (times i.succ) - z (times i.castSucc) ∈ A i} =
        ∏ i : Fin k, Q {z | z (times i.succ) - z (times i.castSucc) ∈ A i}) := by
  sorry
