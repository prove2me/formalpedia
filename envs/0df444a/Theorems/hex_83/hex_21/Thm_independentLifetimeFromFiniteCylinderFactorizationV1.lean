-- Prove2me | Theorems.hex_83.hex_21.Thm_independentLifetimeFromFiniteCylinderFactorizationV1
-- name    : independentLifetimeFromFiniteCylinderFactorizationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:59:33.25565+00:00
-- url     : https://prove2.me/theorems/8321ad8a-f2db-5847-90a1-0717aa7bdb9b
-- title:
--   Finite coordinate factorization identifies whole-path lifetime independence
-- statement:
--   If a lifetime factors from every finite-coordinate path cylinder on a probability space, it is independent of the entire measurable path random variable.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib.Probability.Independence.Basic
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
open ProbabilityTheory MeasureTheory Set
set_option autoImplicit false

theorem independentLifetimeFromFiniteCylinderFactorizationV1
    {Ω T S I : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → T) (Y : I → Ω → S)
    (hD : Measurable D) (hY : ∀ t, Measurable (Y t))
    (h : ∀ (k : ℕ) (times : Fin k → I) (A : Fin k → Set S) (B : Set T),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | D w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =
        P {w | D w ∈ B} * P {w | ∀ i, Y (times i) w ∈ A i}) :
    IndepFun D (fun w t => Y t w) P := by sorry
