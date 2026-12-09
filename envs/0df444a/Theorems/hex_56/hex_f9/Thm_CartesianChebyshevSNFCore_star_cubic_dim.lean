-- Prove2me | Theorems.hex_56.hex_f9.Thm_CartesianChebyshevSNFCore_star_cubic_dim
-- name    : CartesianChebyshevSNFCore.star_cubic_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:30.256975+00:00
-- url     : https://prove2.me/theorems/56f9648d-b4ec-580c-b8ec-e37b73945487
-- title:
--   Star cubic dim: Dimension balance for Theorem 4.1(i) (cubic star factorization): 2*n + (m - 3)*n + n = m*n for m >= 3
-- statement:
--   Dimension balance for Theorem 4.1(i) (cubic star factorization): 2*n + (m - 3)*n + n = m*n for m >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.star_cubic_dim` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L151-L156

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.star_cubic_dim (m n : Nat) (hm : 3 <= m) : 2 * n + (m - 3) * n + n = m * n := by sorry
