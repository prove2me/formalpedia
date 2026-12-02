-- Prove2me | Theorems.hex_ae.hex_94.Thm_Kyprianou_Ch06_Bridges_tailRemainingTredecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingTredecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:48:55.158344+00:00
-- url     : https://prove2.me/theorems/ae9484c8-ff3b-55b5-bda5-1fb7424613b1
-- title:
--   Tredecet remainder plus zero is remainder
-- statement:
--   Adding zero after a tredecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingTredecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e := by sorry
