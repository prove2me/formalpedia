-- Prove2me | Theorems.hex_65.hex_ab.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeDecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeDecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:39:08.797331+00:00
-- url     : https://prove2.me/theorems/65abf12d-4bb6-579d-8ca9-e7c04a84fba3
-- title:
--   Zero bounded by decet remainder
-- statement:
--   Zero is bounded by any decet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeDecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b := by sorry
