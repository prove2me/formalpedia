-- Prove2me | Theorems.hex_55.hex_39.Thm_QuantumThermomajorization_correlated_thermal_min_catalyst_dinf_cost
-- name    : QuantumThermomajorization.correlated_thermal_min_catalyst_dinf_cost
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:25:16.820599+00:00
-- url     : https://prove2.me/theorems/5539de57-482b-56bf-b354-b50cfe515e76
-- title:
--   Correlated thermal min catalyst dinf cost: Theorem 23 (Thm 6.1a): Mandatory minimum D_inf free-energy cost for correlated
-- statement:
--   Theorem 23 (Thm 6.1a): Mandatory minimum D_inf free-energy cost for correlated
--       thermal catalysis when r_p < r_q: from rho_SC <= r_p*r_c*(gamma_S x gamma_C)
--       taking Tr_C gives r_q <= r_p*r_c, so any catalyst enabling correlated catalysis
--       must obey r_c >= r_q / r_p > 1 (hence a Gibbs bath r_c = 1 is strictly forbidden).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.correlated_thermal_min_catalyst_dinf_cost` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L542-L567

theorem QuantumThermomajorization.correlated_thermal_min_catalyst_dinf_cost (rpn rpd rqn rqd rcn rcd : Int)
    (hrqd : 0 < rqd) (hrcd : 0 < rcd)
    (hlt : rpn * rqd < rqn * rpd)
    (hcorr : rqn * (rpd * rcd) ≤ rqd * (rpn * rcn)) :
    -- Forces r_c > 1 (rcd < rcn) whenever r_p > 0:
    0 < rpn → rcd < rcn := by sorry
