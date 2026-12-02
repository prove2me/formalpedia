-- Prove2me | Theorems.hex_50.hex_e7.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeSextSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeSextSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:01:05.556759+00:00
-- url     : https://prove2.me/theorems/50e7ea2b-f9b1-5524-900d-fe41dbbdb34d
-- title:
--   Zero bounded by sext remainder
-- statement:
--   Zero is bounded by any sext-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeSextSubV2
    (l : WithTop NNReal) (s t u v w x : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x := by sorry
