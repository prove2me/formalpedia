-- Prove2me | Theorems.hex_9c.hex_21.Thm_CartesianChebyshevSNFCore_chebU_neg
-- name    : CartesianChebyshevSNFCore.chebU_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:31:17.655136+00:00
-- url     : https://prove2.me/theorems/9c21bb9e-10b2-5ee9-83f1-e27c6132a505
-- title:
--   Cheb U neg: Parity symmetry of monic Chebyshev polynomials: U_k(-x) = (-1)^k * U_k(x)
-- statement:
--   Parity symmetry of monic Chebyshev polynomials: U_k(-x) = (-1)^k * U_k(x).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.chebU_neg` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L30-L56

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.chebU_neg : ∀ k : Nat, ∀ x : Int, chebU k (-x) = ((-1 : Int) ^ k) * chebU k x := by sorry
