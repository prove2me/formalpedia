-- Prove2me | Theorems.hex_79.hex_7c.Thm_SpectralSidonCore_hessenberg_d2_exact_recovery
-- name    : SpectralSidonCore.hessenberg_d2_exact_recovery
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:04:23.567172+00:00
-- url     : https://prove2.me/theorems/797c2793-11de-5a7a-b44f-fe579a64b0d5
-- title:
--   Hessenberg d2 exact recovery: Theorem 1 (d=2 Hessenberg Exact Integer Recovery):
-- statement:
--   Theorem 1 (d=2 Hessenberg Exact Integer Recovery):
--       If s1 - s2 >= N, s1' - s2' >= N, and 0 <= 8*u, 8*u' < 2*N + 1, then identical
--       trace (s1 + s2) and determinant (s1*s2 - 2*u) uniquely determine (s1, s2, u).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.hessenberg_d2_exact_recovery` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L10-L51

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.hessenberg_d2_exact_recovery
    (N s1 s2 u s1' s2' u' : Int)
    (hX : N ≤ s1 - s2) (hX' : N ≤ s1' - s2')
    (hu0 : 0 ≤ u) (hu1 : 8 * u < 2 * N + 1)
    (hu0' : 0 ≤ u') (hu1' : 8 * u' < 2 * N + 1)
    (htr : s1 + s2 = s1' + s2')
    (hdet : s1 * s2 - 2 * u = s1' * s2' - 2 * u') :
    s1 = s1' ∧ s2 = s2' ∧ u = u' := by sorry
