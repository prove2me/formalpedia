-- Prove2me | Theorems.hex_87.hex_f3.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSubLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:32:52.50048+00:00
-- url     : https://prove2.me/theorems/87f3bde4-498f-5c95-9679-0aa428970759
-- title:
--   Double remainder bounded by single remainder
-- statement:
--   Removing a second cut cannot increase the surviving remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic double-remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSubLeSelfV2
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s - t ≤ l.untopD 0 - s := by sorry
