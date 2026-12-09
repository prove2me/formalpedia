-- Prove2me | Theorems.hex_d4.hex_aa.Thm_DistanceMatrixSNFCore_odd_cycle_det_cof_coprime
-- name    : DistanceMatrixSNFCore.odd_cycle_det_cof_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:45:37.762133+00:00
-- url     : https://prove2.me/theorems/d4aa629a-f435-5bac-8e92-6ed8190ad002
-- title:
--   Odd cycle det cof coprime: 11. Odd-cycle determinant/cofactor coprimality: gcd(r*(r+1), 2*r+1) = 1
-- statement:
--   11. Odd-cycle determinant/cofactor coprimality: gcd(r*(r+1), 2*r+1) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.odd_cycle_det_cof_coprime` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L99-L109

theorem DistanceMatrixSNFCore.odd_cycle_det_cof_coprime (r : Nat) :
    Nat.gcd (r * (r + 1)) (2 * r + 1) = 1 := by sorry
