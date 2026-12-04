-- Prove2me | Theorems.hex_79.hex_62.Thm_finiteAtomicRectangleCountsAreMarkedPoissonV9
-- name    : finiteAtomicRectangleCountsAreMarkedPoissonV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:54.217404+00:00
-- url     : https://prove2.me/theorems/79627e06-63ee-5973-b55b-4091bd11f15d
-- title:
--   Finite atomic Poisson measure counts realize a marked Poisson process
-- statement:
--   Counting the actual atoms before time t whose mark belongs to B yields a natural-valued marked point process. When the representing set is locally finite and positive in time, measurable Poisson rectangle counts give the exact Chapter 6 marked Poisson process laws, even for a mark space without measurable singletons.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Set.Card
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem finiteAtomicRectangleCountsAreMarkedPoissonV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (N : Ω → Measure (NNReal × E)) (S : Ω → Set (NNReal × E))
    (hM : Measurable N) (hp : ∀ w, ∀ a ∈ S w, 0 < a.1)
    (hf : ∀ w t, {a ∈ S w | a.1 ≤ t}.Finite)
    (hCount : ∀ w s t B, MeasurableSet B →
      N w (Ioc s t ×ˢ B) = ((S w ∩ (Ioc s t ×ˢ B)).ncard : ENNReal))
    (hRect : ∀ k : Nat, ∀ a b : Fin k → NNReal, ∀ B : Fin k → Set E, ∀ c : Fin k → Nat,
      (∀ i, a i ≤ b i ∧ MeasurableSet (B i)) →
      (∀ i j : Fin k, i ≠ j → b i ≤ a j ∨ b j ≤ a i ∨ Disjoint (B i) (B j)) →
      P {w | ∀ i, N w (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)} =
        ∏ i, poissonMeasure ((b i - a i) * (ν (B i)).toNNReal) {c i}) :
    IsMarkedPoissonPointProcess P ν (fun w t B => {a ∈ S w | a.1 ≤ t ∧ a.2 ∈ B}.ncard) := by sorry
