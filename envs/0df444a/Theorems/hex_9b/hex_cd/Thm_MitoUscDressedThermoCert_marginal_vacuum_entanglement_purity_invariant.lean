-- Prove2me | Theorems.hex_9b.hex_cd.Thm_MitoUscDressedThermoCert_marginal_vacuum_entanglement_purity_invariant
-- name    : MitoUscDressedThermoCert.marginal_vacuum_entanglement_purity_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:33:46.874818+00:00
-- url     : https://prove2.me/theorems/9bcd4e5f-1123-5e95-8d11-3d06e4495146
-- title:
--   Marginal vacuum entanglement purity invariant
-- statement:
--   Theorem 8: Exact Marginal Vacuum Entanglement / Symplectic Purity Invariant det(2 V_a) > 1: 2*(nu_p^2 + nu_m^2) - (nu_p + nu_m)^2 = (nu_p - nu_m)^2 = 4*g^2 > 0 whenever nu_p != nu_m! Thus det(2 V_a) = 2*(nu_p^2 + nu_m^2) / (nu_p + nu_m)^2 = 1 + 4*g^2 / (nu_p + nu_m)^2 > 1 strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.marginal_vacuum_entanglement_purity_invariant` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L129-L139

theorem MitoUscDressedThermoCert.marginal_vacuum_entanglement_purity_invariant (nu_p nu_m : Int) (hne : nu_m < nu_p) :
    2 * (nu_p * nu_p + nu_m * nu_m) - (nu_p + nu_m) * (nu_p + nu_m)
      = (nu_p - nu_m) * (nu_p - nu_m) /\
    (nu_p + nu_m) * (nu_p + nu_m) < 2 * (nu_p * nu_p + nu_m * nu_m) := by sorry
