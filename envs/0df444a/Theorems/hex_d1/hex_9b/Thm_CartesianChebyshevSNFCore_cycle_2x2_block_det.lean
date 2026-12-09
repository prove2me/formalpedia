-- Prove2me | Theorems.hex_d1.hex_9b.Thm_CartesianChebyshevSNFCore_cycle_2x2_block_det
-- name    : CartesianChebyshevSNFCore.cycle_2x2_block_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:07.280911+00:00
-- url     : https://prove2.me/theorems/d19b8afd-d0ba-512a-976d-5d2100db0e91
-- title:
--   Cycle 2x2 block det: Exact identity behind Theorem 3.1 determinant:
-- statement:
--   Exact identity behind Theorem 3.1 determinant:
--       (y + u_{m-3}) * u_{m-1} - (1 + u_{m-2})^2 = y * u_{m-1} - 2 * u_{m-2} - 2
--       whenever u_{m-1} * u_{m-3} - u_{m-2}^2 = -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.cycle_2x2_block_det` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L127-L135

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.cycle_2x2_block_det (y um1 um2 um3 : Int)
    (hcass : um1 * um3 - um2 * um2 = -1) :
    (y + um3) * um1 - (1 + um2) * (1 + um2) = y * um1 - 2 * um2 - 2 := by sorry
