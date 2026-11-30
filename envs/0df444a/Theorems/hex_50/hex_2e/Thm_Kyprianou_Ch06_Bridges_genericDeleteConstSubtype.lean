-- Prove2me | Theorems.hex_50.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericDeleteConstSubtype
-- name    : Kyprianou.Ch06.Bridges.genericDeleteConstSubtype
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:51:55.961057+00:00
-- url     : https://prove2.me/theorems/502e1445-ee90-5f54-8571-9027c031b5c3
-- title:
--   genericDeleteConstSubtype
-- statement:
--   Generalise the existing remotely proved scalar Chapter 6 adapter to an arbitrary measurable codomain with the required algebraic or topological structure. This supports joint vector increments, not coordinatewise independence.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

theorem Kyprianou.Ch06.Bridges.genericDeleteConstSubtype
    {Ω ι E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [DecidableEq ι] [Zero E]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (f : ι → Ω → E) (k : ι)
    (hconst : f k = fun _ => 0)
    (haway : ProbabilityTheory.iIndepFun
      (fun j : {j : ι // j ≠ k} => f j.val) P) :
    ProbabilityTheory.iIndepFun f P := by
  sorry
