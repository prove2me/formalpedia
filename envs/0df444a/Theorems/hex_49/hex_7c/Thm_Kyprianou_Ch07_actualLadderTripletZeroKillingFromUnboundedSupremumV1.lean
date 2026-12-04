-- Prove2me | Theorems.hex_49.hex_7c.Thm_Kyprianou_Ch07_actualLadderTripletZeroKillingFromUnboundedSupremumV1
-- name    : Kyprianou.Ch07.actualLadderTripletZeroKillingFromUnboundedSupremumV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:19:57.925617+00:00
-- url     : https://prove2.me/theorems/497c749d-49c8-51f7-92db-f25d258c731c
-- title:
--   Unbounded supremum implies zero killing of the actual ladder triplet
-- statement:
--   If the actual supremum is almost surely unbounded, an actual ascending ladder triplet has zero killing.

import Mathlib
import Theorems.hex_87.hex_32.Thm_Kyprianou_Ch06_WorkerC_ladderUnboundedSupremumLaw
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.actualLadderTripletZeroKillingFromUnboundedSupremumV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (ku : ℂ → ℂ → ℂ)
    (hKU : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z))
    (η d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet η d ν φ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ku 0 (q:ℂ) = (φ q:ℂ)) :
    η = 0 := by sorry
