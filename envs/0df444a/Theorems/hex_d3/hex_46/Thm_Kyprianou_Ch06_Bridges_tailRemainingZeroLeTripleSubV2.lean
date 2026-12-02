-- Prove2me | Theorems.hex_d3.hex_46.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeTripleSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeTripleSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:50:17.270087+00:00
-- url     : https://prove2.me/theorems/d3469678-9905-5999-8231-2006cd6546b8
-- title:
--   Zero bounded by triple remainder
-- statement:
--   Zero is bounded by any triple-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeTripleSubV2
    (l : WithTop NNReal) (s t u : NNReal) :
    0 ≤ l.untopD 0 - s - t - u := by sorry
