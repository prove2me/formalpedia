-- Prove2me | Theorems.hex_d3.hex_b1.Thm_CartesianChebyshevSNFCore_path_collapse_dim
-- name    : CartesianChebyshevSNFCore.path_collapse_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:13.014708+00:00
-- url     : https://prove2.me/theorems/d3b172eb-58a2-57d4-b9e8-d938dff9a1b2
-- title:
--   Path collapse dim: Dimension balance for Theorem 2.1 (path collapse): (m - 1) * n + n = m * n for m >= 1
-- statement:
--   Dimension balance for Theorem 2.1 (path collapse): (m - 1) * n + n = m * n for m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.path_collapse_dim` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L139-L143

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.path_collapse_dim (m n : Nat) (hm : 1 <= m) : (m - 1) * n + n = m * n := by sorry
