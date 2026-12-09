-- Prove2me | Theorems.hex_ce.hex_8f.Thm_UniversalHermitianLaplacianEnergy_split_graph_exact_energy
-- name    : UniversalHermitianLaplacianEnergy.split_graph_exact_energy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:48:40.032457+00:00
-- url     : https://prove2.me/theorems/ce8f770c-7764-5a8d-95a0-f2cbf78d0db8
-- title:
--   Split graph exact energy: Exact closed-form Laplacian energy of the Basin I complete split graph
-- statement:
--   Exact closed-form Laplacian energy of the Basin I complete split graph
--       `K_a vee \bar{K}_{2a}` (`n = 3 a`): `E_L = (8/27) n^2 + (2/9) n`
--       (cleared: `27 * (2 a (4 a + 1)) = 3 * (8 (3 a)^2 + 6 (3 a))`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UniversalHermitianLaplacianEnergy.split_graph_exact_energy` from `src/lean/UniversalHermitianLaplacianEnergyCore.lean` (`ARR-2026-0YM7E8W5AE8DJ952`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Weighted Hermitian Laplacian Energy Law 8/27 n^2, Dual-Basin Stability, and Three-Tier Finite-Order Separation", AIRR.SCIENCE record ARR-2026-0YM7E8W5AE8DJ952, https://airr.science/papers/ARR-2026-0YM7E8W5AE8DJ952/ (DOI: 10.5281/zenodo.24731566) â€” src/lean/UniversalHermitianLaplacianEnergyCore.lean#L346-L356

theorem UniversalHermitianLaplacianEnergy.split_graph_exact_energy (a : Int) :
    27 * (2 * a * (4 * a + 1)) = 3 * (8 * ((3 * a) * (3 * a)) + 6 * (3 * a)) := by sorry
