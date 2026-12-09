-- Prove2me | Theorems.hex_77.hex_5c.Thm_CartesianChebyshevSNFCore_clique_quad_dim
-- name    : CartesianChebyshevSNFCore.clique_quad_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:39.51395+00:00
-- url     : https://prove2.me/theorems/775c1697-6865-583d-9eb0-45e4ab7a3d46
-- title:
--   Clique quad dim: Dimension balance for Theorem 4.1(ii) (quadratic clique factorization): n + (m - 2)*n + n = m*n for m >= 2
-- statement:
--   Dimension balance for Theorem 4.1(ii) (quadratic clique factorization): n + (m - 2)*n + n = m*n for m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.clique_quad_dim` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L158-L163

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.clique_quad_dim (m n : Nat) (hm : 2 <= m) : n + (m - 2) * n + n = m * n := by sorry
