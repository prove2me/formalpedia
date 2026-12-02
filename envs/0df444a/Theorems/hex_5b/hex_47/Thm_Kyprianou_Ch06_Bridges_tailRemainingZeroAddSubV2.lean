-- Prove2me | Theorems.hex_5b.hex_47.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroAddSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroAddSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:36:05.145676+00:00
-- url     : https://prove2.me/theorems/5b478117-bcd0-5637-b567-4b51f2e87f2b
-- title:
--   Zero plus remainder is remainder
-- statement:
--   Adding zero to the surviving remainder leaves it unchanged. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroAddSubV2
    (l : WithTop NNReal) (s : NNReal) :
    0 + (l.untopD 0 - s) = l.untopD 0 - s := by sorry
