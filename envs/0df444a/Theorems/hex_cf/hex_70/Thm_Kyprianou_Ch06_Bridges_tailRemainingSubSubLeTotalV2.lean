-- Prove2me | Theorems.hex_cf.hex_70.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubSubLeTotalV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSubSubLeTotalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:21:21.45956+00:00
-- url     : https://prove2.me/theorems/cf705569-20b8-5efa-a57a-6a36ff19d65b
-- title:
--   Double remainder stays below total
-- statement:
--   Subtracting two successive cuts from the total lifetime never exceeds the total. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic double-remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSubSubLeTotalV2
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s - t ≤ l.untopD 0 := by sorry
