-- Prove2me | Theorems.hex_ac.hex_d1.Thm_SchmidtHolonomyMatching_T25_alpha_theta_master_sos_identity
-- name    : SchmidtHolonomyMatching.T25_alpha_theta_master_sos_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:32:09.774289+00:00
-- url     : https://prove2.me/theorems/acd1bcd3-e03a-5c67-bd95-e95de0fa4760
-- title:
--   T25 alpha theta master sos identity: T25: MASTER ONE-LINE SOS IDENTITY (ALL m = d-1, t in Z):
-- statement:
--   T25: MASTER ONE-LINE SOS IDENTITY (ALL m = d-1, t in Z):
--       (d^2 + d - 1)*(1 + m*t^2)^2 - (d*(1 + m*t)^2*(1 + m*t^2) + d*m*(1 + m*t^4))
--       = m * (1 - t)^2 * (m*t - 1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T25_alpha_theta_master_sos_identity` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L235-L249

theorem SchmidtHolonomyMatching.T25_alpha_theta_master_sos_identity (m t : Int) :
    let d := m + 1
    let u := 1 + m * t * t
    let v := 1 + m * t
    (d * d + d - 1) * (u * u)
      - (d * (v * v) * u + d * m * (1 + m * t * t * t * t))
    = m * ((1 - t) * (1 - t)) * ((m * t - 1) * (m * t - 1)) := by sorry
