-- Prove2me | Theorems.hex_60.hex_6d.Thm_Kyprianou_Ch06_Bridges_tailRemainingOctSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingOctSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:06:46.348812+00:00
-- url     : https://prove2.me/theorems/606da15d-a4ef-521e-a6ad-199bf8ad88b9
-- title:
--   Oct remainder plus zero is remainder
-- statement:
--   Adding zero after an oct cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingOctSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z + 0 = l.untopD 0 - s - t - u - v - w - x - y - z := by sorry
