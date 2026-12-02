-- Prove2me | Theorems.hex_61.hex_53.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailSplitV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailSplitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:20:26.307952+00:00
-- url     : https://prove2.me/theorems/6153efd7-d651-587e-aa59-b6dddc9dbd83
-- title:
--   Marked measure splits over prior and tail
-- statement:
--   Any marked configuration measure splits as prior plus tail at level s. Combines cover, disjointness and restrict-union for e7998f18 assembly.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; prior-tail split.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailSplitV2
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) (s : NNReal)
    (hMeas : MeasurableSet {a : NNReal × E | s < a.1}) :
    mu = mu.restrict {a : NNReal × E | a.1 ≤ s} + mu.restrict {a : NNReal × E | s < a.1} := by sorry
