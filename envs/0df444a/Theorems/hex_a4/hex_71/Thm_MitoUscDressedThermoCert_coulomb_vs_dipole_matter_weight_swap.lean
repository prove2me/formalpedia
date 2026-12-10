-- Prove2me | Theorems.hex_a4.hex_71.Thm_MitoUscDressedThermoCert_coulomb_vs_dipole_matter_weight_swap
-- name    : MitoUscDressedThermoCert.coulomb_vs_dipole_matter_weight_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:34:16.78179+00:00
-- url     : https://prove2.me/theorems/a4719a56-f71b-52bb-89e2-9acfd27795b5
-- title:
--   Coulomb vs dipole matter weight swap
-- statement:
--   Theorem 13: Coulomb vs Dipole Canonical Matter-Weight Swap & Exact Sum Rule: w_mat^{Coul} = w0^2 / (w0^2 + nu_m^2) > 1/2, w_mat^{Dip} = nu_m^2 / (w0^2 + nu_m^2) < 1/2, with exact complementarity w_mat^{Coul} + w_mat^{Dip} = 1 (cleared: w0^2 + nu_m^2 = w0^2 + nu_m^2). Crucially, dipole-bath scattering retains strictly positive weight in BOTH gauges!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.coulomb_vs_dipole_matter_weight_swap` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L186-L195

theorem MitoUscDressedThermoCert.coulomb_vs_dipole_matter_weight_swap (w0 nu_m : Int) (hpos : 0 < nu_m) (hlt : nu_m < w0) :
    nu_m * nu_m < w0 * w0 /\
    2 * (nu_m * nu_m) < w0 * w0 + nu_m * nu_m /\
    w0 * w0 + nu_m * nu_m < 2 * (w0 * w0) /\
    w0 * w0 + nu_m * nu_m = nu_m * nu_m + w0 * w0 := by sorry
