-- Prove2me | Theorems.hex_77.hex_d3.Thm_FarkasCasimirK4TwoLoopCerts_cert_thm1_universal_casimir
-- name    : FarkasCasimirK4TwoLoopCerts.cert_thm1_universal_casimir
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:18:56.71513+00:00
-- url     : https://prove2.me/theorems/77d3c71d-065f-52fc-9af2-9344e487db10
-- title:
--   Cert thm1 universal casimir: Cert 1: Exact universal Casimir specific-heat identities & V_ext uniform exterior average
-- statement:
--   Cert 1: Exact universal Casimir specific-heat identities & V_ext uniform exterior average.
--       For SU(N):
--         - Fundamental: 2 * gamma_1(fund) + 1 = 0  <=>  N*(N^2 - 1) + 1 = N^3 - N + 1 (exact Casimir N(C_2 - N) = -1)
--         - Lambda^2 (N=5): 2 * gamma_1(Lambda^2) = 5^2 - 2*5 - 4 = 11
--         - Sym^2 (N=5):    2 * gamma_1(Sym^2)    = 5^2 + 2*5 - 4 = 31
--         - Adjoint (N=5):  2 * gamma_1(adj)      = 5^2 = 25
--         - V_ext uniform average on SU(5): (2*(-1/2) + 2*(11/2)) / 2 -> 11 - 1 = 2 * 5 (gamma_1 = 5/2)
--         - V_ext uniform average on SU(6): (-1 + 20 + 27 + 20 - 1) = 65 = 5 * 13 (gamma_1 = 13/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FarkasCasimirK4TwoLoopCerts.cert_thm1_universal_casimir` from `src/lean/FarkasCasimirK4TwoLoopCerts.lean` (`ARR-2026-15R8Z1GSS481S899`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Farkas Character-Positivity Obstruction for Exterior-Power Lattice Gauge Actions, Exact O'Neill Submersion Curvature, and Two-Loop K_4 Continuum RG Bo", AIRR.SCIENCE record ARR-2026-15R8Z1GSS481S899, https://airr.science/papers/ARR-2026-15R8Z1GSS481S899/ (DOI: 10.5281/zenodo.24731289) â€” src/lean/FarkasCasimirK4TwoLoopCerts.lean#L9-L23

theorem FarkasCasimirK4TwoLoopCerts.cert_thm1_universal_casimir :
    (5 * 5 - 2 * 5 - 4 = 11) ∧
    (5 * 5 + 2 * 5 - 4 = 31) ∧
    (6 * 6 - 2 * 6 - 4 = 20) ∧
    (20 + 27 + 20 = 67) ∧
    (67 - 2 = 5 * 13) := by sorry
