-- Prove2me | Theorems.hex_b2.hex_f2.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_subset_Icc
-- name    : Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_subset_Icc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:26:47.617762+00:00
-- url     : https://prove2.me/theorems/b2f23e55-8264-5640-863e-6fdaa390d3e8
-- title:
--   Closure of lower digit set lies in [0, diameter k]
-- statement:
--   For $k \ge 2$, the topological closure of $\mathrm{lowerDigitSet}(k)$ is contained in $[0, \mathrm{diameter}(k)]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, hull of S)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_subset_Icc (k : ℕ) (hk : 2 ≤ k) : closure (lowerDigitSet k) ⊆ Set.Icc 0 (diameter k) := by sorry
