-- Prove2me | Theorems.hex_57.hex_95.Thm_CartesianChebyshevSNFCore_rook_signless_perron_id
-- name    : CartesianChebyshevSNFCore.rook_signless_perron_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:33:05.086832+00:00
-- url     : https://prove2.me/theorems/579573ad-95a2-54e1-a3c6-9601407f1a3e
-- title:
--   Rook signless perron id: Rook's graph Q(K_a [] K_b) Perron eigenvalue identity on 1_a:
-- statement:
--   Rook's graph Q(K_a [] K_b) Perron eigenvalue identity on 1_a:
--       (a+b-4)*(a+2*b-4) + a*(3*a+3*b-8) = (2*a+b-4)*(2*a+2*b-4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.rook_signless_perron_id` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L180-L219

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.rook_signless_perron_id (a b : Int) :
    (a + b - 4) * (a + 2 * b - 4) + a * (3 * a + 3 * b - 8) =
      (2 * a + b - 4) * (2 * a + 2 * b - 4) := by sorry
