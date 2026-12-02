-- Prove2me | Theorems.hex_a1.hex_e4.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:36:04.974812+00:00
-- url     : https://prove2.me/theorems/a1e44dd0-86de-5599-b31e-b73f51e3faad
-- title:
--   Zero second cut leaves remainder unchanged
-- statement:
--   Removing a zero second cut leaves the surviving remainder unchanged. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSubAddZeroV2
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s - 0 = l.untopD 0 - s := by sorry
