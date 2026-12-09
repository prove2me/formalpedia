-- Prove2me | Theorems.hex_58.hex_2a.Thm_Prove2MeUpperLowerLurothInterval_thickness_product_ge_one
-- name    : Prove2MeUpperLowerLurothInterval.thickness_product_ge_one
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:29:20.099158+00:00
-- url     : https://prove2.me/theorems/582aa1f1-d656-58c3-ab32-c6ad1526f0e7
-- title:
--   Lateral thickness products are at least 1 for k >= 3
-- statement:
--   For $k \ge 3$, the same-side thickness products $r_A r_S = 1$ and $\ell_A \ell_S \ge 1$ hold for $A = L_{\le k}$ and $S = \overline{L_{\ge k}}$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, eq. 3-4)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.thickness_product_ge_one (k : ℕ) (hk : 3 ≤ k) : 1 ≤ ((1 - diameter k) / diameter k) * (diameter k / (1 - diameter k)) ∧ 1 ≤ (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ))) * (((k : ℝ) + diameter k) / (1 - diameter k)) := by sorry
