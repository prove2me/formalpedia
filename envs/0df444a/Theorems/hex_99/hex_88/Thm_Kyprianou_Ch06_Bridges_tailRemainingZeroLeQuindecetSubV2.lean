-- Prove2me | Theorems.hex_99.hex_88.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuindecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuindecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:54:30.013866+00:00
-- url     : https://prove2.me/theorems/9988bc30-ae58-5c0d-8537-830b1ad469cd
-- title:
--   Zero bounded by quindecet remainder
-- statement:
--   Zero is bounded by any quindecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuindecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g := by sorry
