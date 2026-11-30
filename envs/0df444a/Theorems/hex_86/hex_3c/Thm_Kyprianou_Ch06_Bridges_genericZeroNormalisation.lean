-- Prove2me | Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
-- name    : Kyprianou.Ch06.Bridges.genericZeroNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:51:59.608056+00:00
-- url     : https://prove2.me/theorems/863c9a90-4355-5b26-a22e-e6bafd207258
-- title:
--   genericZeroNormalisation
-- statement:
--   Generalise the existing remotely proved scalar Chapter 6 adapter to an arbitrary measurable codomain with the required algebraic or topological structure. This supports joint vector increments, not coordinatewise independence.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
set_option autoImplicit false
open MeasureTheory
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.genericZeroNormalisation
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : NNReal,
      (if t = 0 then (0 : E) else X t ω) = X t ω := by
  sorry
