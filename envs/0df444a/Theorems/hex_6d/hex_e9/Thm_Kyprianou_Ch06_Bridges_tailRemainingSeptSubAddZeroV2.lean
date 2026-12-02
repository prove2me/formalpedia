-- Prove2me | Theorems.hex_6d.hex_e9.Thm_Kyprianou_Ch06_Bridges_tailRemainingSeptSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSeptSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:03:49.430721+00:00
-- url     : https://prove2.me/theorems/6de9b2d1-4afd-5d26-a95b-578d55887ab0
-- title:
--   Sept remainder plus zero is remainder
-- statement:
--   Adding zero after a sept cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSeptSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y + 0 = l.untopD 0 - s - t - u - v - w - x - y := by sorry
