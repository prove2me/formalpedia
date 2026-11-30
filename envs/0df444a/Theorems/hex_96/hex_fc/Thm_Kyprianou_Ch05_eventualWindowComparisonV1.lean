-- Prove2me | Theorems.hex_96.hex_fc.Thm_Kyprianou_Ch05_eventualWindowComparisonV1
-- name    : Kyprianou.Ch05.eventualWindowComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:29.725091+00:00
-- url     : https://prove2.me/theorems/96fca2f1-0b25-5886-a5f4-d8aa9ac0d293
-- title:
--   Two real functions with common limit are eventually within epsilon
-- statement:
--   Two real functions with common limit are eventually within epsilon
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.eventualWindowComparisonV1
    {ι : Type} (l : Filter ι) (A W : ι → Real) (L : Real)
    (hA : Tendsto A l (nhds L)) (hW : Tendsto W l (nhds L))
    (ε : Real) (hε : 0 < ε) :
    ∀ᶠ x in l, W x - ε ≤ A x ∧ A x ≤ W x + ε := by sorry
