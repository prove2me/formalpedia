-- Prove2me | Theorems.hex_58.hex_42.Thm_MitoUscDressedThermoCert_strict_positive_zpe_shift_all_detunings
-- name    : MitoUscDressedThermoCert.strict_positive_zpe_shift_all_detunings
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:33:17.430367+00:00
-- url     : https://prove2.me/theorems/58428b64-3e2e-561f-a7a4-08209e4df726
-- title:
--   Strict positive zpe shift all detunings
-- statement:
--   Theorem 2: Strictly Positive ZPE Shift Across All Detunings: Whenever nu_p + nu_m >= 0, wc + w0 >= 0, g > 0, and (nu_p + nu_m)^2 = (wc + w0)^2 + 4*g^2, strictly nu_p + nu_m > wc + w0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.strict_positive_zpe_shift_all_detunings` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L45-L56

theorem MitoUscDressedThermoCert.strict_positive_zpe_shift_all_detunings (S U g : Int)
    (hS : 0 <= S) (hU : 0 <= U) (hg : 0 < g)
    (hEq : S * S = U * U + 4 * (g * g)) :
    U < S := by sorry
