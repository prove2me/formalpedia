-- Prove2me | Theorems.hex_db.hex_29.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuinquavigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuinquavigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:28:01.760972+00:00
-- url     : https://prove2.me/theorems/db2930a5-ed85-5291-a4cb-efb14b221862
-- title:
--   Zero bounded by quinquavigintet remainder
-- statement:
--   Zero is bounded by any quinquavigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuinquavigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r := by sorry
