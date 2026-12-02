-- Prove2me | Theorems.hex_6c.hex_dd.Thm_Kyprianou_Ch06_Bridges_tailRemainingPosOfLtTotalV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingPosOfLtTotalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:17:57.52119+00:00
-- url     : https://prove2.me/theorems/6cdd458c-2076-5f66-ba50-862cb68550b6
-- title:
--   Remainder is positive strictly below total
-- statement:
--   Strictly below the total lifetime the translated remainder stays positive. Deterministic NNReal positivity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder positivity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingPosOfLtTotalV2
    (l : WithTop NNReal) (s : NNReal) :
    s < l.untopD 0 → 0 < l.untopD 0 - s := by sorry
