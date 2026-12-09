-- Prove2me | Theorems.hex_7a.hex_5f.Thm_CartesianChebyshevSNFCore_star_lap_poly_id
-- name    : CartesianChebyshevSNFCore.star_lap_poly_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:51.185678+00:00
-- url     : https://prove2.me/theorems/7a5f1f47-00ce-54f4-9ef3-c21c598e2093
-- title:
--   Star lap poly id: Star Laplacian cubic-factor algebraic identity: (L + m - 1)*(L + 1) - (m - 1) = L*(L + m)
-- statement:
--   Star Laplacian cubic-factor algebraic identity: (L + m - 1)*(L + 1) - (m - 1) = L*(L + m).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.star_lap_poly_id` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L165-L169

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.star_lap_poly_id (L m : Int) :
    (L + (m - 1)) * (L + 1) - (m - 1) = L * (L + m) := by sorry
