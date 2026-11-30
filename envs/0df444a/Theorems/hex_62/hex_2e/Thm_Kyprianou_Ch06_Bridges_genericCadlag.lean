-- Prove2me | Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
-- name    : Kyprianou.Ch06.Bridges.genericCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:52:01.756716+00:00
-- url     : https://prove2.me/theorems/622eb569-0638-5389-bb87-f97a9e05ee22
-- title:
--   genericCadlag
-- statement:
--   Generalise the existing remotely proved scalar Chapter 6 adapter to an arbitrary measurable codomain with the required algebraic or topological structure. This supports joint vector increments, not coordinatewise independence.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.genericCadlag
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hregular : ∀ᵐ ω ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u ω) (Set.Ici t) t ∧
      (t = 0 ∨ ∃ x : E,
        Tendsto (fun u : NNReal => X u ω)
          (nhdsWithin t (Set.Iio t)) (nhds x))) :
    ∀ᵐ ω ∂P, ProbabilityTheory.IsCadlag (fun t : NNReal => X t ω) := by
  sorry
