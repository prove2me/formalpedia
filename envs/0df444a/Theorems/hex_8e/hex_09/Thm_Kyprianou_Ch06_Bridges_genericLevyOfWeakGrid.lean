-- Prove2me | Theorems.hex_8e.hex_09.Thm_Kyprianou_Ch06_Bridges_genericLevyOfWeakGrid
-- name    : Kyprianou.Ch06.Bridges.genericLevyOfWeakGrid
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:52:01.810802+00:00
-- url     : https://prove2.me/theorems/8e091e32-c1fa-56eb-8917-ef581f9b0f09
-- title:
--   genericLevyOfWeakGrid
-- statement:
--   Generalise the existing remotely proved scalar Chapter 6 adapter to an arbitrary measurable codomain with the required algebraic or topological structure. This supports joint vector increments, not coordinatewise independence.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.genericLevyOfWeakGrid
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E] [MeasurableSub₂ E] [TopologicalSpace E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hmeas : ∀ t : NNReal, Measurable (X t))
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hlaw : ∀ s t : NNReal,
      P.map (fun ω => X (s + t) ω - X s ω) = P.map (X t))
    (hindep : ProbabilityTheory.HasIndependentIncrements X P)
    (hregular : ∀ᵐ ω ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u ω) (Set.Ici t) t ∧
      (t = 0 ∨ ∃ x : E,
        Tendsto (fun u : NNReal => X u ω)
          (nhdsWithin t (Set.Iio t)) (nhds x))) :
    ProbabilityTheory.IsLevyProcess
      (fun t ω => if t = 0 then (0 : E) else X t ω) P := by
  sorry
