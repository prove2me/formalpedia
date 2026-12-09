-- Prove2me | Theorems.hex_5e.hex_5e.Thm_SkewKasteleynCore_kast_prism_odd_mult_sum
-- name    : SkewKasteleynCore.kast_prism_odd_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:06:56.610805+00:00
-- url     : https://prove2.me/theorems/5e5e2d61-90b1-5282-bb98-3e5bd7cb34ed
-- title:
--   Kast prism odd mult sum (ARR-2026-5RGTY9X0V18VCTZ2)
-- statement:
--   Formalized theorem `SkewKasteleynCore.kast_prism_odd_mult_sum` from **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L96-L98

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.kast_prism_odd_mult_sum (n : Nat) (hn : 3 ≤ n) :
    (2 * n - 2) + 2 = 2 * n := by sorry
