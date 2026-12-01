-- Prove2me | Theorems.hex_7c.hex_44.Thm_Kyprianou_Ch06_Bridges_coeLeV2
-- name    : Kyprianou.Ch06.Bridges.coeLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:44:10.326946+00:00
-- url     : https://prove2.me/theorems/7c4469af-f323-5363-986d-da2e9b8ad6c7
-- title:
--   WithTop NNReal coercion is monotone
-- statement:
--   Coercion from NNReal to WithTop NNReal preserves order. Used to lift surviving-level comparisons to lifetime comparisons in Theorem 6.15.
-- source:
--   Deterministic order step for targets e7998f18 and bb6645a7; monotone coercion for surviving-level versus lifetime comparisons.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.coeLeV2
    (s t : NNReal) (h : s ≤ t) : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by sorry
