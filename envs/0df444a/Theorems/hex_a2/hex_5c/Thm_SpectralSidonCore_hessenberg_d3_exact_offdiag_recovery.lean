-- Prove2me | Theorems.hex_a2.hex_5c.Thm_SpectralSidonCore_hessenberg_d3_exact_offdiag_recovery
-- name    : SpectralSidonCore.hessenberg_d3_exact_offdiag_recovery
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:04:46.69258+00:00
-- url     : https://prove2.me/theorems/a25c9c26-4874-58bd-b086-e0315652b6d6
-- title:
--   Hessenberg d3 exact offdiag recovery: Theorem 3 (d=3 Hessenberg Exact Off-Diagonal Peeling):
-- statement:
--   Theorem 3 (d=3 Hessenberg Exact Off-Diagonal Peeling):
--       Once diagonals (s1, s2, s3) with s1 < s3 are recovered, Euclidean division by 2*(s3 - s1)
--       uniquely recovers all three full-scale upper-triangular entries (u12, u23, u13)
--       whenever 0 <= 4*u13, 4*u13' < 2*(s3 - s1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.hessenberg_d3_exact_offdiag_recovery` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L77-L116

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.hessenberg_d3_exact_offdiag_recovery
    (s1 s3 u12 u23 u13 u12' u23' u13' : Int)
    (hgap : s1 < s3)
    (h0 : 0 ≤ u13) (h1 : 4 * u13 < 2 * (s3 - s1))
    (h0' : 0 ≤ u13') (h1' : 4 * u13' < 2 * (s3 - s1))
    (he2 : 2 * (u12 + u23) = 2 * (u12' + u23'))
    (he3 : 2 * (s3 * u12 + s1 * u23) - 4 * u13 = 2 * (s3 * u12' + s1 * u23') - 4 * u13') :
    u12 = u12' ∧ u23 = u23' ∧ u13 = u13' := by sorry
