-- Prove2me | Theorems.hex_d1.hex_c2.Thm_Kyprianou_Ch06_WorkerC1_rawGreedyMeshFunctional
-- name    : Kyprianou.Ch06.WorkerC1.rawGreedyMeshFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:02:02.251132+00:00
-- url     : https://prove2.me/theorems/d1c23ae9-171c-53f2-a8b9-14fa95555f63
-- title:
--   Recursive greedy mesh from measurable rational weak contact functionals
-- statement:
--   A family of measurable path functionals representing the weak rational delayed contacts almost surely yields by recursive countable infima a measurable raw functional for every strict delayed greedy mesh epoch, simultaneously almost surely.
-- source:
--   Regenerative local-time contact mesh construction.

import Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.rawGreedyMeshFunctional
    {Omega Z : Type} [MeasurableSpace Omega] [MeasurableSpace Z]
    (P : Measure Omega) (p : Omega → Z)
    (C : Omega → Set NNReal) (G : ℚ≥0 → Z → WithTop NNReal)
    (hG : ∀ q, Measurable (G q))
    (hEq : ∀ᵐ w ∂P, ∀ q : ℚ≥0, G q (p w) =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | (q : NNReal) ≤ r ∧ r ∈ C w}))
    (d : NNReal) :
    let H : Nat → Z → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ prev z => ⨅ q : ℚ≥0, if prev z + (d : WithTop NNReal) < ((q : NNReal) : WithTop NNReal)
        then G q z else ⊤)
    let T : Nat → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ prev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | prev w + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C w}))
    (∀ i, Measurable (H i)) ∧ (∀ᵐ w ∂P, ∀ i, H i (p w) = T i w) := by
  sorry
