-- Prove2me | Theorems.hex_8f.hex_4b.Thm_CartesianChebyshevSNFCore_rook_lap_mult_sum
-- name    : CartesianChebyshevSNFCore.rook_lap_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:33:11.130705+00:00
-- url     : https://prove2.me/theorems/8f4be910-f2c7-5c6b-940e-0ded55a25519
-- title:
--   Rook lap mult sum: Rook's graph L(K_a [] K_b) total multiplicity count: a + a*(b-2) + 1 + (a-2) + 1 = a*b for a,b >= 2
-- statement:
--   Rook's graph L(K_a [] K_b) total multiplicity count: a + a*(b-2) + 1 + (a-2) + 1 = a*b for a,b >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.rook_lap_mult_sum` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L221-L227

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.rook_lap_mult_sum (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    a + a * (b - 2) + 1 + (a - 2) + 1 = a * b := by sorry
