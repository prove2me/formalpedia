-- Prove2me | Theorems.hex_79.hex_2d.Thm_CartesianChebyshevSNFCore_ladder_lap_mult_sum
-- name    : CartesianChebyshevSNFCore.ladder_lap_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:33:17.139758+00:00
-- url     : https://prove2.me/theorems/792d9f8c-5723-5d1a-99e8-420cc58c05be
-- title:
--   Ladder lap mult sum: Generalized ladder L(K_a [] P_m) multiplicity sum: (m-1)*a + 1 + (a-2) + 1 = m*a for a >= 2, m >= 1
-- statement:
--   Generalized ladder L(K_a [] P_m) multiplicity sum: (m-1)*a + 1 + (a-2) + 1 = m*a for a >= 2, m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.ladder_lap_mult_sum` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L229-L235

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.ladder_lap_mult_sum (a m : Nat) (ha : 2 <= a) (hm : 1 <= m) :
    (m - 1) * a + 1 + (a - 2) + 1 = m * a := by sorry
