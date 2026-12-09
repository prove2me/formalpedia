-- Prove2me | Theorems.hex_83.hex_6a.Thm_MagneticMedianPlatonic_thm2_dirac_flux_quantization
-- name    : MagneticMedianPlatonic.thm2_dirac_flux_quantization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:58:39.431195+00:00
-- url     : https://prove2.me/theorems/836a0a8f-0144-53fc-aafb-33fb388067f5
-- title:
--   Thm2 dirac flux quantization: Theorem 2 (Dirac Flux Quantization on Spherical Triangulations)
-- statement:
--   Theorem 2 (Dirac Flux Quantization on Spherical Triangulations).
--     Every spherical triangulation on `n >= 4` vertices satisfies `2 * e = 3 * F` and
--     Euler's formula `n - e + F = 2`, which forces `F = 2 * n - 4` and `e = 3 * n - 6`.
--     Consequently `4 | F` (uniform `+i`-flux total monopole charge `Q = F / 4 in Z`)
--     holds if and only if `n` is even (`2 | n`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticMedianPlatonic.thm2_dirac_flux_quantization` from `src/lean/MagneticMedianPlatonicCore.lean` (`ARR-2026-4EQ5W4V4Y595186A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Median Eigenvalue (HL-Index) and Average Energy Laws over Signed, Complex Magnetic, and Quaternionic Graphs: The Platonic +i-Flux Monopole Classification ", AIRR.SCIENCE record ARR-2026-4EQ5W4V4Y595186A, https://airr.science/papers/ARR-2026-4EQ5W4V4Y595186A/ (DOI: 10.5281/zenodo.24731648) â€” src/lean/MagneticMedianPlatonicCore.lean#L57-L76

theorem MagneticMedianPlatonic.thm2_dirac_flux_quantization (n e F : Int)
    (htri : 2 * e = 3 * F) (heuler : n - e + F = 2) :
    (F = 2 * n - 4) ∧ (e = 3 * n - 6) ∧ (4 ∣ F ↔ 2 ∣ n) := by sorry
