-- Prove2me | Theorems.hex_59.hex_b4.Thm_Kyprianou_Ch07_finiteGridVisitTailBoundFromRestartV2
-- name    : Kyprianou.Ch07.finiteGridVisitTailBoundFromRestartV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:21.963589+00:00
-- url     : https://prove2.me/theorems/59b439b1-82d8-5f0c-a0eb-53da2d89f324
-- title:
--   Finite-grid first visits force tail occupation with a uniform restart probability
-- statement:
--   The probability of a finite-grid visit to a smaller interval, multiplied by the probability of one short-stay test, is bounded by the probability of that duration of occupation of the larger interval after the cutoff.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.finiteGridVisitTailBoundFromRestartV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (hX : ∀ t, @Measurable Ω ℝ (F t) _ (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s + u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (T δ : NNReal) (a b : ℝ) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C)
    (hCstay : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      f ∈ C → ∀ u < δ, |f u| ≤ b - a)
    (n : ℕ) (s : Fin n → NNReal) (hs : StrictMono s) (hTs : ∀ i, T ≤ s i) :
    P {w | (fun u => X u w) ∈ C} * P {w | ∃ i : Fin n, |X (s i) w| < a} ≤
      P {w | (δ : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ),
        if |X t.toNNReal w| < b then 1 else 0} := by
  sorry
