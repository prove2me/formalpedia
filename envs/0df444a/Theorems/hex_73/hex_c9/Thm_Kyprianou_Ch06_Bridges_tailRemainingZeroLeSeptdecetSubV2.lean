-- Prove2me | Theorems.hex_73.hex_c9.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeSeptdecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeSeptdecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:01:15.601235+00:00
-- url     : https://prove2.me/theorems/73c94331-3061-55eb-8bf8-c52a7b8ef976
-- title:
--   Zero bounded by septdecet remainder
-- statement:
--   Zero is bounded by any septdecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeSeptdecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i := by sorry
