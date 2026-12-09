-- Prove2me | Theorems.hex_63.hex_a2.Thm_Prove2MeUpperLowerLurothInterval_closure_sum_subset_Icc
-- name    : Prove2MeUpperLowerLurothInterval.closure_sum_subset_Icc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:26:46.962207+00:00
-- url     : https://prove2.me/theorems/63a25a80-79e1-56a3-8c3d-092a7083a060
-- title:
--   Forward inclusion for closure sumset
-- statement:
--   For $k \ge 3$, $L_{\le k} + \overline{L_{\ge k}} \subseteq [\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, forward inclusion)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.closure_sum_subset_Icc (k : ℕ) (hk : 3 ≤ k) : setSum (upperDigitSet k) (closure (lowerDigitSet k)) ⊆ Set.Icc (diameter k) (1 + diameter k) := by sorry
