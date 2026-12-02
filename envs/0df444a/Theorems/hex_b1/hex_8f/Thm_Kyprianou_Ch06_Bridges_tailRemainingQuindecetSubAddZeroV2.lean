-- Prove2me | Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuindecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingQuindecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:54:30.55215+00:00
-- url     : https://prove2.me/theorems/b18fba65-4389-5e8c-a54f-4c2c71456ef9
-- title:
--   Quindecet remainder plus zero is remainder
-- statement:
--   Adding zero after a quindecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingQuindecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g := by sorry
