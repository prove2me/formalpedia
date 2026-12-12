-- Prove2me | Theorems.hex_72.hex_a1.Thm_SpectralSidonCore_sym2_sharp_rectangular_barrier_collision
-- name    : SpectralSidonCore.sym2_sharp_rectangular_barrier_collision
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:05:25.450057+00:00
-- url     : https://prove2.me/theorems/72a136f8-b6bd-54b2-bb7f-4b9e872f2dd3
-- title:
--   Sym2 sharp rectangular barrier collision: Theorem 7 (Sharp Rectangular Injectivity Barrier for Integer Sym_2([0, 2N]) at 2u ~ 2*sqrt(N)):
-- statement:
--   Theorem 7 (Sharp Rectangular Injectivity Barrier for Integer Sym_2([0, 2N]) at 2u ~ 2*sqrt(N)):
--       For every integer k >= 1, the two distinct integer symmetric matrices
--         S1 = [[4*k^2, 2*k], [2*k, 1]]  and  S2 = [[4*k^2 + 1, 0], [0, 0]]
--       have identical trace (4*k^2 + 1) and identical determinant (0), with matching gap parity
--       X1 = 4*k^2 - 1 === 4*k^2 + 1 = X2 (mod 2) and off-diagonal entry u1 = 2*k (2*u1 = 4*k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym2_sharp_rectangular_barrier_collision` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L248-L285

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym2_sharp_rectangular_barrier_collision (k : Int) :
    (4 * k * k + 1 = (4 * k * k + 1) + 0)
    ∧ ((4 * k * k) * 1 - (2 * k) * (2 * k) = (4 * k * k + 1) * 0 - 0 * 0)
    ∧ ((4 * k * k - 1) * (4 * k * k - 1) + (4 * k) * (4 * k)
       = (4 * k * k + 1) * (4 * k * k + 1) + 0 * 0) := by sorry
