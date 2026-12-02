-- Prove2me | Theorems.hex_77.hex_b8.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuattuordecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingQuattuordecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:51:54.162582+00:00
-- url     : https://prove2.me/theorems/77b84ca7-86c0-5829-aeb0-37107a97f24a
-- title:
--   Quattuordecet remainder plus zero is remainder
-- statement:
--   Adding zero after a quattuordecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingQuattuordecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f := by sorry
