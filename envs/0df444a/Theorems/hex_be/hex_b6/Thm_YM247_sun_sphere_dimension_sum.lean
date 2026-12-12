-- Prove2me | Theorems.hex_be.hex_b6.Thm_YM247_sun_sphere_dimension_sum
-- name    : YM247.sun_sphere_dimension_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:18:36.604245+00:00
-- url     : https://prove2.me/theorems/beb69cd3-8db4-5fe6-8d85-8167199ff511
-- title:
--   Sun sphere dimension sum: Theorem 2a: Exact dimension identity sum_{j=2}^N (2j - 1) = N^2 - 1 for all N >= 2
-- statement:
--   Theorem 2a: Exact dimension identity sum_{j=2}^N (2j - 1) = N^2 - 1 for all N >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.sun_sphere_dimension_sum` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L200-L214

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.sun_sphere_dimension_sum (N : Nat) (hN : N ≥ 2) :
    sumOddFrom3 N = N * N - 1 := by sorry
