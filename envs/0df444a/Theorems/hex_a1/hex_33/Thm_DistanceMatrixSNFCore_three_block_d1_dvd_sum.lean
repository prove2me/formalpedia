-- Prove2me | Theorems.hex_a1.hex_33.Thm_DistanceMatrixSNFCore_three_block_d1_dvd_sum
-- name    : DistanceMatrixSNFCore.three_block_d1_dvd_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:45:25.880099+00:00
-- url     : https://prove2.me/theorems/a1336288-b282-502a-b6a4-7e71c8c21816
-- title:
--   Three block d1 dvd sum: 19. Three-block divisibility: gcd(c1, gcd(c2, c3)) divides a1*c2*c3 + a2*c1*c3 + a3*c1*c2
-- statement:
--   19. Three-block divisibility: gcd(c1, gcd(c2, c3)) divides a1*c2*c3 + a2*c1*c3 + a3*c1*c2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.three_block_d1_dvd_sum` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L183-L196

theorem DistanceMatrixSNFCore.three_block_d1_dvd_sum (a1 a2 a3 c1 c2 c3 : Nat) :
    Nat.gcd c1 (Nat.gcd c2 c3) ∣ (a1 * c2 * c3 + a2 * c1 * c3 + a3 * c1 * c2) := by sorry
