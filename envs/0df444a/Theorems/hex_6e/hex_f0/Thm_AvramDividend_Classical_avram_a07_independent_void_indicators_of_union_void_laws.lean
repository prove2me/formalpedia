-- Prove2me | Theorems.hex_6e.hex_f0.Thm_AvramDividend_Classical_avram_a07_independent_void_indicators_of_union_void_laws
-- name    : AvramDividend.Classical.avram_a07_independent_void_indicators_of_union_void_laws
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:27:30.931561+00:00
-- url     : https://prove2.me/theorems/6ef0989e-66e1-5829-a056-ab426b5efe2a
-- title:
--   Independent occupancy indicators from Poisson union void probabilities
-- statement:
--   For disjoint measurable mark cells, the Poisson void formula for every finite union implies joint independence of their occupancy indicators. The proof uses exact measure additivity and the finite-intersection characterisation of independent events. This avoids a separate multinomial rare-cell limit.
-- source:
--   Poisson void probability multiplicativity under disjoint intensity additivity.

import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a07_independent_void_indicators_of_union_void_laws
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) (M : Ω → Measure E) (B : ι → Set E)
    (hMeas : ∀ i, MeasurableSet (B i))
    (hEval : ∀ i, Measurable (fun ω => M ω (B i)))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hFin : ∀ i, ν (B i) ≠ ⊤)
    (hVoid : ∀ S : Finset ι,
      P {ω | M ω (⋃ i ∈ S, B i) = 0} =
        ENNReal.ofReal (Real.exp (-(ν (⋃ i ∈ S, B i)).toReal))) :
    iIndepFun (fun i ω => if M ω (B i) = 0 then (0 : ℕ) else 1) P := by sorry
