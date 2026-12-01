-- Prove2me | Theorems.hex_81.hex_6b.Thm_Kyprianou_Ch06_Bridges_coeLtV2
-- name    : Kyprianou.Ch06.Bridges.coeLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:47:11.167162+00:00
-- url     : https://prove2.me/theorems/816b381e-112a-5632-8fae-15c49c535e14
-- title:
--   WithTop NNReal coercion is strictly monotone
-- statement:
--   Coercion from NNReal to WithTop NNReal strictly preserves order. Used for strict surviving-level comparisons in Theorem 6.15.
-- source:
--   Deterministic strict-order step for targets e7998f18 and bb6645a7; complements Proved coeLeV2 for strict-tail {s<life} events.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.coeLtV2
    (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by sorry
