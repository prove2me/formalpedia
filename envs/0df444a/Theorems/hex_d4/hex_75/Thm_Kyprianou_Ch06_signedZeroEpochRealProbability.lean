-- Prove2me | Theorems.hex_d4.hex_75.Thm_Kyprianou_Ch06_signedZeroEpochRealProbability
-- name    : Kyprianou.Ch06.signedZeroEpochRealProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:50:20.489229+00:00
-- url     : https://prove2.me/theorems/d4752684-d8ba-558a-b9ab-0ae8464e1215
-- title:
--   Real zero-epoch probability from signed logarithm
-- statement:
--   The zero-epoch mass equals the exponential of minus the absolutely summable geometrically discounted sign-probability series.
-- source:
--   Kyprianou (2006), Chapter 6, Exercises 6.8–6.9

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem signedZeroEpochRealProbability {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (B : Set Real) (hB : MeasurableSet B)
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (hLog : ∀ s : Real, 0<s → s≤1 →
      (∫ w, (↑(s^K w):Complex) ∂P) =
        Complex.exp (-∑' n : Nat, (↑(q^(n+1)/(n+1:Real)):Complex) *
          (∫ w, if S (n+1) w∈B then 1-(↑(s^(n+1)):Complex) else 0 ∂P))) :
    (P {w | K w=0}).toReal =
      Real.exp (-(∑' n : Nat, q^(n+1)/(n+1:Real)*(P {w | S (n+1) w∈B}).toReal)) := by
  sorry
end Kyprianou.Ch06
