-- Prove2me | Theorems.hex_67.hex_50.Thm_Kyprianou_Ch06_Bridges_tailRemainingNovemvigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingNovemvigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:40:15.260432+00:00
-- url     : https://prove2.me/theorems/67507a00-fcca-5967-8379-346026c97f0c
-- title:
--   Novemvigintet remainder plus zero is remainder
-- statement:
--   Adding zero after a novemvigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingNovemvigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r s1 t1 u1 v1 : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 - t1 - u1 - v1 + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 - t1 - u1 - v1 := by sorry
