-- Prove2me | Theorems.hex_4b.hex_8b.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuattuorvigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuattuorvigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:25:18.828706+00:00
-- url     : https://prove2.me/theorems/4b8b561a-be82-5401-9ff8-88f752544863
-- title:
--   Zero bounded by quattuorvigintet remainder
-- statement:
--   Zero is bounded by any quattuorvigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuattuorvigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q := by sorry
