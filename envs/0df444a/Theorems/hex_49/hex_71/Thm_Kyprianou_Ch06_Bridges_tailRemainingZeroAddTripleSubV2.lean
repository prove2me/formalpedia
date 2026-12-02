-- Prove2me | Theorems.hex_49.hex_71.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroAddTripleSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroAddTripleSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:50:16.952161+00:00
-- url     : https://prove2.me/theorems/4971bc7d-dff0-593c-84ee-5ff3376cc463
-- title:
--   Zero plus triple remainder is remainder
-- statement:
--   Adding zero to the triple-cut remainder leaves it unchanged. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroAddTripleSubV2
    (l : WithTop NNReal) (s t u : NNReal) :
    0 + (l.untopD 0 - s - t - u) = l.untopD 0 - s - t - u := by sorry
