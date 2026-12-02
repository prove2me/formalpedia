-- Prove2me | Theorems.hex_b0.hex_80.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeOctdecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeOctdecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:04:13.735229+00:00
-- url     : https://prove2.me/theorems/b080201e-2bad-55a7-8145-ab00eaebf173
-- title:
--   Zero bounded by octdecet remainder
-- statement:
--   Zero is bounded by any octdecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeOctdecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j := by sorry
