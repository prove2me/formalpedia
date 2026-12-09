-- Prove2me | Theorems.hex_6e.hex_3f.Thm_SkewKasteleynCore_gauge_horizontal_edge
-- name    : SkewKasteleynCore.gauge_horizontal_edge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:05:59.554465+00:00
-- url     : https://prove2.me/theorems/6e3fba5e-6c60-5a1f-b506-d515021dba3d
-- title:
--   Gauge horizontal edge: (b) Horizontal edge gauge: delta(r,c) * delta(r,c+1) = (-1)^r where delta(r,c) = (-1)^(r*c)
-- statement:
--   (b) Horizontal edge gauge: delta(r,c) * delta(r,c+1) = (-1)^r where delta(r,c) = (-1)^(r*c).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewKasteleynCore.gauge_horizontal_edge` from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L25-L32

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.gauge_horizontal_edge (r c : Nat) :
    (r * c + r * (c + 1)) % 2 = r % 2 := by sorry
