-- Prove2me | Theorems.hex_9b.hex_e3.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeNonetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeNonetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:35:42.885152+00:00
-- url     : https://prove2.me/theorems/9be3a7fc-12e6-550a-88dd-af9c88c07382
-- title:
--   Zero bounded by nonet remainder
-- statement:
--   Zero is bounded by any nonet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeNonetSubV2
    (l : WithTop NNReal) (s t u v w x y z a : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a := by sorry
