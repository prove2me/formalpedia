-- Prove2me | Theorems.hex_6e.hex_c2.Thm_Kyprianou_Ch06_Bridges_priorUnionTailV2
-- name    : Kyprianou.Ch06.Bridges.priorUnionTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:20:01.291472+00:00
-- url     : https://prove2.me/theorems/6ec2a506-d27e-5300-9989-574802eebfa4
-- title:
--   Prior and tail label sets cover everything
-- statement:
--   Every excursion label is either at or below s or strictly above s. Used to split the configuration into prior and tail in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: prior/tail cover needs the label dichotomy. Small step toward e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorUnionTailV2 (s : NNReal) : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = Set.univ := by sorry
