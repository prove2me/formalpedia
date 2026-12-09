-- Prove2me | Theorems.hex_8b.hex_c3.Thm_DistanceMatrixSNFCore_odd_cycle_bezout_sq
-- name    : DistanceMatrixSNFCore.odd_cycle_bezout_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:44:43.525246+00:00
-- url     : https://prove2.me/theorems/8bc333e4-a626-5d57-a163-64b696dd0040
-- title:
--   Odd cycle bezout sq: 10. Odd-cycle quadratic Bezout identity: 4 * (r * (r + 1)) + 1 = (2*r + 1)^2
-- statement:
--   10. Odd-cycle quadratic Bezout identity: 4 * (r * (r + 1)) + 1 = (2*r + 1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.odd_cycle_bezout_sq` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L87-L97

theorem DistanceMatrixSNFCore.odd_cycle_bezout_sq (r : Nat) :
    4 * (r * (r + 1)) + 1 = (2 * r + 1) * (2 * r + 1) := by sorry
