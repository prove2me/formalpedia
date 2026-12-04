-- Prove2me | Theorems.hex_87.hex_37.Thm_section5_tensor_power_basis_entry
-- name    : section5_tensor_power_basis_entry
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T22:23:40.505809+00:00
-- url     : https://prove2.me/theorems/873724ec-9ded-5971-a1e4-f959dd7a2622
-- title:
--   Computational-basis entries of the Hermite tensor-power operator
-- statement:
--   A matrix entry of the recursively defined tensor power between two basis strings is the product of the corresponding one-register entries, including the empty product for zero registers. This identifies the analytic tensor operator in the Hermite error bound with the product of physical circuit entries.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2, Eq. (162)–(164). Coordinate semantics of the analytic tensor power.

import Mathlib
import Definitions.hex_72.hex_7f.Def_Section5Verified_Section5HermiteTransfer

set_option autoImplicit false

theorem section5_tensor_power_basis_entry {I J : Type*} [Fintype I] [Fintype J]
    (A : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J) (n : ℕ)
    (x : Fin n → I) (y : Fin n → J) :
    section5_tensor_power A n (EuclideanSpace.basisFun (Fin n → I) ℂ x) y =
      ∏ j : Fin n, A (EuclideanSpace.basisFun I ℂ (x j)) (y j) := by sorry
