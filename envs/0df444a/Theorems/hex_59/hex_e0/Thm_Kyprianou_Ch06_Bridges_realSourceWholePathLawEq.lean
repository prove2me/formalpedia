-- Prove2me | Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
-- name    : Kyprianou.Ch06.Bridges.realSourceWholePathLawEq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:03:39.213004+00:00
-- url     : https://prove2.me/theorems/59e0c944-1e68-55c3-aec3-19d64a21508d
-- title:
--   realSourceWholePathLawEq
-- statement:
--   Equality of every marginal of two Chapter 6 Lévy processes determines their entire coordinate path law.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.realSourceWholePathLawEq
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (Y : NNReal → Λ → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hY : Kyprianou.Ch06.IsRealLevyProcess Q Y)
    (hl : ∀ t, P.map (X t) = Q.map (Y t)) :
    P.map (fun w t => X t w) = Q.map (fun w t => Y t w)  := by
  sorry
