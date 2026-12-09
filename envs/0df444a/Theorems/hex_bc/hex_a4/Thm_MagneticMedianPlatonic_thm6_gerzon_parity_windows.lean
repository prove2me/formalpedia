-- Prove2me | Theorems.hex_bc.hex_a4.Thm_MagneticMedianPlatonic_thm6_gerzon_parity_windows
-- name    : MagneticMedianPlatonic.thm6_gerzon_parity_windows
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:59:03.766809+00:00
-- url     : https://prove2.me/theorems/bca496e8-11ae-5ca1-84bc-885748f49b9a
-- title:
--   Thm6 gerzon parity windows: Theorem 6 (Odd Complete-Graph Gerzon Parity Windows)
-- statement:
--   Theorem 6 (Odd Complete-Graph Gerzon Parity Windows).
--     - For `r = 2` (`K_5`): Real Gerzon `3 < 5`, Complex Gerzon `4 < 5`, Quaternionic Gerzon `6 >= 5`.
--     - For `r = 3` (`K_7`): Real Gerzon `6 < 7`, Complex Gerzon `9 >= 7`.
--     - For all `r >= 4`: Real Gerzon `r*(r+1)/2 >= 2*r + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticMedianPlatonic.thm6_gerzon_parity_windows` from `src/lean/MagneticMedianPlatonicCore.lean` (`ARR-2026-4EQ5W4V4Y595186A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Median Eigenvalue (HL-Index) and Average Energy Laws over Signed, Complex Magnetic, and Quaternionic Graphs: The Platonic +i-Flux Monopole Classification ", AIRR.SCIENCE record ARR-2026-4EQ5W4V4Y595186A, https://airr.science/papers/ARR-2026-4EQ5W4V4Y595186A/ (DOI: 10.5281/zenodo.24731648) â€” src/lean/MagneticMedianPlatonicCore.lean#L174-L193

theorem MagneticMedianPlatonic.thm6_gerzon_parity_windows (r : Int) (hr : 4 ≤ r) :
    (2 * 2 + 1 > 2 * (2 + 1) / 2) ∧
    (2 * 2 + 1 > 2 * 2) ∧
    (2 * 2 + 1 ≤ 2 * 2 * 2 - 2) ∧
    (2 * 3 + 1 > 3 * (3 + 1) / 2) ∧
    (2 * 3 + 1 ≤ 3 * 3) ∧
    (2 * (2 * r + 1) ≤ r * (r + 1)) := by sorry
