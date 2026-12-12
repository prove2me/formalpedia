-- Prove2me | Theorems.hex_a0.hex_38.Thm_SpectralSidonCore_hessenberg_d3_cycle_expansion
-- name    : SpectralSidonCore.hessenberg_d3_cycle_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:04:35.684333+00:00
-- url     : https://prove2.me/theorems/a03881c8-baa2-565f-b7f9-72c5314f8dc6
-- title:
--   Hessenberg d3 cycle expansion: Theorem 2 (d=3 Hessenberg Exact Interval-Cycle Expansion):
-- statement:
--   Theorem 2 (d=3 Hessenberg Exact Interval-Cycle Expansion):
--       Verifies the exact 3x3 determinant expansion of det(tI - S) for upper-Hessenberg S
--       with subdiagonal 2 across all values of t.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.hessenberg_d3_cycle_expansion` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L53-L75

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.hessenberg_d3_cycle_expansion
    (t s1 s2 s3 u12 u23 u13 : Int) :
    (t - s1) * ((t - s2) * (t - s3) - (-u23) * (-2))
    - (-u12) * ((-2) * (t - s3) - (-u23) * 0)
    + (-u13) * ((-2) * (-2) - (t - s2) * 0)
    = (t - s1) * (t - s2) * (t - s3)
      - 2 * u12 * (t - s3) - 2 * u23 * (t - s1) - 4 * u13 := by sorry
