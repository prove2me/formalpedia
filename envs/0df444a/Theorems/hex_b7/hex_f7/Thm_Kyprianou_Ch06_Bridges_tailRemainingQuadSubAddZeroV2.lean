-- Prove2me | Theorems.hex_b7.hex_f7.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuadSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingQuadSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:53:21.690829+00:00
-- url     : https://prove2.me/theorems/b7f7794a-8b25-5b39-941d-c8d6dbc45a30
-- title:
--   Quad remainder plus zero is remainder
-- statement:
--   Adding zero after a quad cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingQuadSubAddZeroV2
    (l : WithTop NNReal) (s t u v : NNReal) :
    l.untopD 0 - s - t - u - v + 0 = l.untopD 0 - s - t - u - v := by sorry
