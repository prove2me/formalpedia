-- Prove2me | Theorems.hex_94.hex_d5.Thm_Kyprianou_Ch06_Bridges_tailRemainingOctdecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingOctdecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:04:13.323229+00:00
-- url     : https://prove2.me/theorems/94d54a28-0a58-5975-bffb-17012f213ccd
-- title:
--   Octdecet remainder plus zero is remainder
-- statement:
--   Adding zero after an octdecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingOctdecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j := by sorry
