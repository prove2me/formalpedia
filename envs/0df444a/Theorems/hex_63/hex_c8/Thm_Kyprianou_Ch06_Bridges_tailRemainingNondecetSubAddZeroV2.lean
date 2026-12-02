-- Prove2me | Theorems.hex_63.hex_c8.Thm_Kyprianou_Ch06_Bridges_tailRemainingNondecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingNondecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:07:28.29285+00:00
-- url     : https://prove2.me/theorems/63c87908-8bf2-58ed-9d52-42546cd2f788
-- title:
--   Nondecet remainder plus zero is remainder
-- statement:
--   Adding zero after a nondecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingNondecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k := by sorry
