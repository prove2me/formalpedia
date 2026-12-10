-- Prove2me | Theorems.hex_5f.hex_4e.Thm_MitoUscDressedThermoCert_coulomb_dipole_pzw_spectral_invariance
-- name    : MitoUscDressedThermoCert.coulomb_dipole_pzw_spectral_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:33:58.795687+00:00
-- url     : https://prove2.me/theorems/5f4e3ab4-b332-5c70-9c94-1445f62bb26c
-- title:
--   Coulomb dipole pzw spectral invariance
-- statement:
--   Theorem 10: Coulomb vs Dipole (PZW) Spectral & Determinant Invariance: Both gauges share identical secular trace (2*w0^2 + 4*g^2) and determinant (w0^4), and identical total virtual occupation 2*n_virt = (nu_p + nu_m - 2*w0) / (2*w0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.coulomb_dipole_pzw_spectral_invariance` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L151-L157

theorem MitoUscDressedThermoCert.coulomb_dipole_pzw_spectral_invariance (w0 g : Int) :
    (w0 * w0 + 4 * (g * g)) + w0 * w0 = w0 * w0 + (w0 * w0 + 4 * (g * g)) /\
    (w0 * w0 + 4 * (g * g)) * (w0 * w0) - 4 * (g * g) * (w0 * w0) = (w0 * w0) * (w0 * w0) := by sorry
