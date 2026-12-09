-- Prove2me | Theorems.hex_77.hex_58.Thm_CartesianChebyshevSNFCore_chebU_cassini
-- name    : CartesianChebyshevSNFCore.chebU_cassini
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:31:29.414719+00:00
-- url     : https://prove2.me/theorems/775883e8-b4e6-543d-b011-83e213ad617d
-- title:
--   Cheb U cassini: Exact Chebyshev Cassini identity over Int for all k >= 0 and x : Int:
-- statement:
--   Exact Chebyshev Cassini identity over Int for all k >= 0 and x : Int:
--       U_{k+2}(x) * U_k(x) - (U_{k+1}(x))^2 = -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.chebU_cassini` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L58-L82

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.chebU_cassini : ∀ k : Nat, ∀ x : Int,
    chebU (k + 2) x * chebU k x - chebU (k + 1) x * chebU (k + 1) x = -1 := by sorry
