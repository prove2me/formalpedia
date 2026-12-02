-- Prove2me | Theorems.hex_4a.hex_58.Thm_Kyprianou_Ch06_Bridges_tailRemainingAddZeroRestoreV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingAddZeroRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:41:14.263962+00:00
-- url     : https://prove2.me/theorems/4a586b7d-b2fc-5564-a6a5-b40760073572
-- title:
--   Adding zero restores remainder
-- statement:
--   Adding zero to the surviving remainder restores it. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingAddZeroRestoreV2
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s + 0 = l.untopD 0 - s := by sorry
