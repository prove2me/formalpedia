-- Prove2me | Theorems.hex_8d.hex_87.Thm_finiteLethalTimeMarkPoissonRectangleLawV9
-- name    : finiteLethalTimeMarkPoissonRectangleLawV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:16.762341+00:00
-- url     : https://prove2.me/theorems/8d87220d-b8fa-55e5-9e2e-4549aee61a64
-- title:
--   Time and mark rectangles of the lethal measure obey the product Poisson law
-- statement:
--   For an abstract Poisson random measure with finite mark intensity, disjoint half-open time and mark rectangles have independent Poisson counts with means equal to interval length times mark mass. This gives precisely the natural-count rectangle law needed by the Chapter 6 first-mark theorem.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem finiteLethalTimeMarkPoissonRectangleLawV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (T : Measure NNReal) [SFinite T] (hT : ∀ s t : NNReal, s ≤ t → T (Ioc s t) = (↑(t-s) : ENNReal))
    (N : Ω → Measure (NNReal × E))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (T.prod ν) N)
    (k : Nat) (a b : Fin k → NNReal) (B : Fin k → Set E) (c : Fin k → Nat)
    (hB : ∀ i, a i ≤ b i ∧ MeasurableSet (B i))
    (hd : ∀ i j : Fin k, i ≠ j → b i ≤ a j ∨ b j ≤ a i ∨ Disjoint (B i) (B j)) :
    P {w | ∀ i, N w (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)} =
      ∏ i, poissonMeasure ((b i - a i) * (ν (B i)).toNNReal) {c i} := by sorry
