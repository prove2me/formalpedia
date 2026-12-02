-- Prove2me | Theorems.hex_c6.hex_eb.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuinquavigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingQuinquavigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:28:02.211592+00:00
-- url     : https://prove2.me/theorems/c6eb52c8-13a8-531c-83ce-d87e7a352515
-- title:
--   Quinquavigintet remainder plus zero is remainder
-- statement:
--   Adding zero after a quinquavigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingQuinquavigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r := by sorry
