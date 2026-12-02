-- Prove2me | Theorems.hex_4c.hex_8f.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeTrevigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeTrevigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:22:32.587597+00:00
-- url     : https://prove2.me/theorems/4c8f3cea-dbed-5efa-b69e-ecf33ee0f483
-- title:
--   Zero bounded by trevigintet remainder
-- statement:
--   Zero is bounded by any trevigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeTrevigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p := by sorry
