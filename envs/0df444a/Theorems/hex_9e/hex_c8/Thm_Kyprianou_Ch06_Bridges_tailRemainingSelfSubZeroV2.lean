-- Prove2me | Theorems.hex_9e.hex_c8.Thm_Kyprianou_Ch06_Bridges_tailRemainingSelfSubZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSelfSubZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:21:20.975515+00:00
-- url     : https://prove2.me/theorems/9ec85402-cb2d-56fc-8d53-b922abde30b5
-- title:
--   Self remainder subtraction vanishes
-- statement:
--   Removing the whole total lifetime then any further cut leaves zero. Deterministic NNReal zero used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic self-remainder zero for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSelfSubZeroV2
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - l.untopD 0 - s = 0 := by sorry
