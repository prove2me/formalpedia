-- Prove2me | Theorems.hex_d4.hex_24.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeDuovigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeDuovigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:18:16.202915+00:00
-- url     : https://prove2.me/theorems/d4244e4c-039d-5ff2-927e-494c6c107f0f
-- title:
--   Zero bounded by duovigintet remainder
-- statement:
--   Zero is bounded by any duovigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeDuovigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o := by sorry
