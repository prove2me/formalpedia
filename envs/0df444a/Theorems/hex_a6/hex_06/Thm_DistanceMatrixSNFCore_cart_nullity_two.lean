-- Prove2me | Theorems.hex_a6.hex_06.Thm_DistanceMatrixSNFCore_cart_nullity_two
-- name    : DistanceMatrixSNFCore.cart_nullity_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:43:56.768934+00:00
-- url     : https://prove2.me/theorems/a6064a3f-428b-5b62-98a5-837d8fb62444
-- title:
--   Cart nullity two: 2. Exact Cartesian-product nullity split: n1*n2 = (n1+n2-1) + (n1-1)*(n2-1)
-- statement:
--   2. Exact Cartesian-product nullity split: n1*n2 = (n1+n2-1) + (n1-1)*(n2-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.cart_nullity_two` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L21-L34

theorem DistanceMatrixSNFCore.cart_nullity_two (n1 n2 : Nat) (h1 : n1 ≥ 1) (h2 : n2 ≥ 1) :
    n1 * n2 = (n1 + n2 - 1) + (n1 - 1) * (n2 - 1) := by sorry
