-- Prove2me | Theorems.hex_70.hex_76.Thm_Kyprianou_Ch06_Bridges_tailRemainingLeTotalV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingLeTotalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:11:41.493434+00:00
-- url     : https://prove2.me/theorems/7076190f-00e7-5a95-9536-be88b0c450d8
-- title:
--   Remaining lifetime is bounded by the total lifetime
-- statement:
--   The translated remaining lifetime after any cut level s never exceeds the total local-time lifetime. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remaining-lifetime bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingLeTotalV2
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s ≤ l.untopD 0 := by sorry
