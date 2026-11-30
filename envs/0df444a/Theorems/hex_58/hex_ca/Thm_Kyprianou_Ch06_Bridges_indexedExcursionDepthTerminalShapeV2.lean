-- Prove2me | Theorems.hex_58.hex_ca.Thm_Kyprianou_Ch06_Bridges_indexedExcursionDepthTerminalShapeV2
-- name    : Kyprianou.Ch06.Bridges.indexedExcursionDepthTerminalShapeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:15:24.838286+00:00
-- url     : https://prove2.me/theorems/58ca3e5d-968b-5e1f-bf70-475f8021835c
-- title:
--   Canonical indexed excursion depth and terminal shape
-- statement:
--   The depth is the stipulated supremum and the optional terminal mark and stopped tail have their canonical definitions, conditional only on nonnegative finite recovery height.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The indexed excursion has its prescribed interior depth and stopped
terminal shape, provided its finite recovery value is nonnegative. -/
theorem Kyprianou.Ch06.Bridges.indexedExcursionDepthTerminalShapeV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (z : ExcursionMarkDataV2)
    (hz : indexedExcursionDataV2 X L s w = some z)
    (hn : z.2.1 ≠ ⊤ → 0 ≤ z.1 (z.2.1.untopD 0)) :
    z.2.2.1 = (⨆ r : {r : NNReal // 0 < r ∧
      (r : WithTop NNReal) < z.2.1}, ENNReal.ofReal (-z.1 r.1)) ∧
    (if z.2.1 = ⊤ then z.2.2.2 = none else
      let b := z.2.1.untopD 0
      0 ≤ z.1 b ∧ z.2.2.2 = some (z.1 b).toNNReal ∧
      ∀ r : NNReal, b ≤ r → z.1 r = z.1 b) := by
  sorry
