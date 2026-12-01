-- Prove2me | Theorems.hex_59.hex_7c.Thm_Kyprianou_Ch06_Bridges_priorInterTailEmptyV2
-- name    : Kyprianou.Ch06.Bridges.priorInterTailEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:25:59.695151+00:00
-- url     : https://prove2.me/theorems/597c24dd-870f-586b-b74c-f934d7179363
-- title:
--   Prior and tail label sets are disjoint as intersection
-- statement:
--   No label is both at/below s and strictly above s. Intersection form of the prior/tail partition for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: disjoint prior/tail as empty intersection. Small step toward e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorInterTailEmptyV2 (s : NNReal) : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = ∅ := by sorry
