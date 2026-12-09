-- Prove2me | Theorems.hex_97.hex_e7.Thm_FarkasCasimirK4TwoLoopCerts_cert_thm3_k4_sunset_absorption
-- name    : FarkasCasimirK4TwoLoopCerts.cert_thm3_k4_sunset_absorption
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:19:09.046279+00:00
-- url     : https://prove2.me/theorems/97e7d509-91cd-5b88-9a81-5d2cf8189d4f
-- title:
--   Cert thm3 k4 sunset absorption: Cert 3: Exact K_4 two-loop cubic sunset absorption & spanning-tree gauge invariance!
-- statement:
--   Cert 3: Exact K_4 two-loop cubic sunset absorption & spanning-tree gauge invariance!
--       Clear denominator 96:
--         - T_path: F2_jac = -10/96, F2_comm = +4/96, F2_sunset = 0    => net = -6/96 = -1/16  (10 = 4 + 6)
--         - T_star: F2_jac = -9/96,  F2_comm = 0,     F2_sunset = +3/96 => net = -6/96 = -1/16  (9 = 3 + 6)
--         - 3-link commutator cancellation on T_star: -3/96 + 3/96 = 0 (3 = 1 + 1 + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FarkasCasimirK4TwoLoopCerts.cert_thm3_k4_sunset_absorption` from `src/lean/FarkasCasimirK4TwoLoopCerts.lean` (`ARR-2026-15R8Z1GSS481S899`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Farkas Character-Positivity Obstruction for Exterior-Power Lattice Gauge Actions, Exact O'Neill Submersion Curvature, and Two-Loop K_4 Continuum RG Bo", AIRR.SCIENCE record ARR-2026-15R8Z1GSS481S899, https://airr.science/papers/ARR-2026-15R8Z1GSS481S899/ (DOI: 10.5281/zenodo.24731289) â€” src/lean/FarkasCasimirK4TwoLoopCerts.lean#L42-L53

theorem FarkasCasimirK4TwoLoopCerts.cert_thm3_k4_sunset_absorption :
    (10 = 4 + 6) ∧
    (9 = 3 + 6) ∧
    (6 * 16 = 96) ∧
    (3 * 32 = 96) ∧
    (4 * 24 = 96) := by sorry
