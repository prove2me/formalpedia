-- Prove2me | Theorems.hex_4d.hex_b5.Thm_FiniteFreeOttoVillani_fixed_var_all_d_ge_14_poly_pos
-- name    : FiniteFreeOttoVillani.fixed_var_all_d_ge_14_poly_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:47.544528+00:00
-- url     : https://prove2.me/theorems/4db5ee54-cf61-51ec-8c66-47c222d073df
-- title:
--   Fixed var all d ge 14 poly pos: (25) Universal fixed-variance Hermite phase-transition polynomial certificate for ALL d >= 14:
-- statement:
--   (25) Universal fixed-variance Hermite phase-transition polynomial certificate for ALL d >= 14:
--       1440 * (3 * Delta F_lb(d) - I_ub(d)) = 161*d^2 - 1887*d - 3494 > 0 for ALL d >= 14,
--       certifying (1/2) I_Herm(x^(d)(3/4)) / Delta F_Herm(x^(d)(3/4)) < 3/2 for every d >= 14!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.fixed_var_all_d_ge_14_poly_pos` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L369-L379

theorem FiniteFreeOttoVillani.fixed_var_all_d_ge_14_poly_pos (d : Int) (hd : 14 ≤ d) :
    0 < 161 * (d * d) - 1887 * d - 3494 := by sorry
