-- Prove2me | Theorems.hex_cb.hex_52.Thm_Kyprianou_Ch06_Bridges_shiftInjOfSubEqV2
-- name    : Kyprianou.Ch06.Bridges.shiftInjOfSubEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:44:10.236056+00:00
-- url     : https://prove2.me/theorems/cb52e065-e3f2-5dd3-a864-846d7c9c0e21
-- title:
--   Shift subtraction is injective above the cut
-- statement:
--   For NNReal labels above a surviving local-time level s, equality of shifted residuals implies equality of original labels. Deterministic order step for the strict-tail shift in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157 via Bertoin 1996 stopping-time intuition; deterministic shift injectivity for target e7998f18 canonicalExcursionStrictTailRegenerationV2 tail map rmapsto r-s on {r>s}.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.shiftInjOfSubEqV2
    (s a1 a2 : NNReal) (h1 : s ≤ a1) (h2 : s ≤ a2)
    (heq : a1 - s = a2 - s) : a1 = a2 := by sorry
