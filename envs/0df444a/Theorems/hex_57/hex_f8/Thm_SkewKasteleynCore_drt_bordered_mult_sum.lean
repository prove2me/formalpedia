-- Prove2me | Theorems.hex_57.hex_f8.Thm_SkewKasteleynCore_drt_bordered_mult_sum
-- name    : SkewKasteleynCore.drt_bordered_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:07:31.631932+00:00
-- url     : https://prove2.me/theorems/57f81ef7-0275-5eed-bff0-57a9d3bf0110
-- title:
--   Drt bordered mult sum (ARR-2026-5RGTY9X0V18VCTZ2)
-- statement:
--   Formalized theorem `SkewKasteleynCore.drt_bordered_mult_sum` from **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L118-L120

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.drt_bordered_mult_sum (k : Nat) :
    ((4 * k + 3) + 1) / 2 + ((4 * k + 3) + 1) / 2 = (4 * k + 3) + 1 := by sorry
