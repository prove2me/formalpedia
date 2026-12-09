-- Prove2me | Theorems.hex_7d.hex_db.Thm_SkewKasteleynCore_paley_cube_four_tier_S_sum
-- name    : SkewKasteleynCore.paley_cube_four_tier_S_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:07:49.869068+00:00
-- url     : https://prove2.me/theorems/7ddbe550-7d05-5eb7-87fe-79b5e2b1804d
-- title:
--   Paley cube four tier S sum (ARR-2026-5RGTY9X0V18VCTZ2)
-- statement:
--   Formalized theorem `SkewKasteleynCore.paley_cube_four_tier_S_sum` from **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L135-L137

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.paley_cube_four_tier_S_sum (q r : Nat) (hq : q % 2 = 1) (hr2 : 2 ≤ r) (hr : 2 * r ≤ q + 1) :
    r + ((q + 1) / 2 - r) + ((q + 1) / 2 - r) + (r - 2) + 1 = q := by sorry
