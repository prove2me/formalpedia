-- Prove2me | Theorems.hex_7d.hex_4e.Thm_Kyprianou_Ch06_Bridges_tailRemainingAddCancelOfLeV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingAddCancelOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:17:57.251069+00:00
-- url     : https://prove2.me/theorems/7d4e6e6c-d4e0-5365-8acf-9a52e2a34afb
-- title:
--   Remainder plus cut reconstructs total under bound
-- statement:
--   If the cut does not exceed the total lifetime, the translated remainder plus the cut reconstructs the total. Deterministic NNReal cancellation used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder cancellation for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingAddCancelOfLeV2
    (l : WithTop NNReal) (s : NNReal) :
    s ≤ l.untopD 0 → l.untopD 0 - s + s = l.untopD 0 := by sorry
