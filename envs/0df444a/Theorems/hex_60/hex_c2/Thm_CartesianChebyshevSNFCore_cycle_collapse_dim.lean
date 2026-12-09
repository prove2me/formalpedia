-- Prove2me | Theorems.hex_60.hex_c2.Thm_CartesianChebyshevSNFCore_cycle_collapse_dim
-- name    : CartesianChebyshevSNFCore.cycle_collapse_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:21.008953+00:00
-- url     : https://prove2.me/theorems/60c23827-661c-5a9c-9a2c-a3abe976a41b
-- title:
--   Cycle collapse dim: Dimension balance for Theorem 3.1 (cycle collapse): (m - 2) * n + 2 * n = m * n for m >= 2
-- statement:
--   Dimension balance for Theorem 3.1 (cycle collapse): (m - 2) * n + 2 * n = m * n for m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.cycle_collapse_dim` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L145-L149

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.cycle_collapse_dim (m n : Nat) (hm : 2 <= m) : (m - 2) * n + 2 * n = m * n := by sorry
