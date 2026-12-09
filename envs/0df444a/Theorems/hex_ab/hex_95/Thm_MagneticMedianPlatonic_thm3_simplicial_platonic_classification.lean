-- Prove2me | Theorems.hex_ab.hex_95.Thm_MagneticMedianPlatonic_thm3_simplicial_platonic_classification
-- name    : MagneticMedianPlatonic.thm3_simplicial_platonic_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:58:44.868234+00:00
-- url     : https://prove2.me/theorems/ab95ae19-2c8b-59fb-934f-33a43269cb59
-- title:
--   Thm3 simplicial platonic classification: Theorem 3 (Complete Classification of Regular Spherical Triangulations)
-- statement:
--   Theorem 3 (Complete Classification of Regular Spherical Triangulations).
--     A `d`-regular spherical triangulation satisfies `d * n = 2 * e`, `2 * e = 3 * F`,
--     and `n - e + F = 2`, which forces `(6 - d) * n = 12` and `3 <= d <= 5`.
--     The ONLY integer solutions are the three simplicial Platonic solids:
--     Tetrahedron `(d=3, n=4, F=4, Q=1)`, Octahedron `(d=4, n=6, F=8, Q=2)`,
--     and Icosahedron `(d=5, n=12, F=20, Q=5)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticMedianPlatonic.thm3_simplicial_platonic_classification` from `src/lean/MagneticMedianPlatonicCore.lean` (`ARR-2026-4EQ5W4V4Y595186A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Median Eigenvalue (HL-Index) and Average Energy Laws over Signed, Complex Magnetic, and Quaternionic Graphs: The Platonic +i-Flux Monopole Classification ", AIRR.SCIENCE record ARR-2026-4EQ5W4V4Y595186A, https://airr.science/papers/ARR-2026-4EQ5W4V4Y595186A/ (DOI: 10.5281/zenodo.24731648) â€” src/lean/MagneticMedianPlatonicCore.lean#L78-L112

theorem MagneticMedianPlatonic.thm3_simplicial_platonic_classification (d n e F : Int)
    (hd : 3 ≤ d) (hn : 4 ≤ n)
    (hreg : d * n = 2 * e) (htri : 2 * e = 3 * F) (heuler : n - e + F = 2) :
    ((6 - d) * n = 12) ∧
    ((d = 3 ∧ n = 4 ∧ F = 4) ∨ (d = 4 ∧ n = 6 ∧ F = 8) ∨ (d = 5 ∧ n = 12 ∧ F = 20)) := by sorry
