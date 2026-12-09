-- Prove2me | Theorems.hex_cd.hex_63.Thm_HybridK4BurgersCerts_cert_thm1_wilson_univ_and_factor
-- name    : HybridK4BurgersCerts.cert_thm1_wilson_univ_and_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:30:01.553465+00:00
-- url     : https://prove2.me/theorems/cd63318d-e555-5ff4-a953-5d5364404a29
-- title:
--   Cert thm1 wilson univ and factor: Theorem 1: Exact Wilson 1-plaquette `N^2` cancellation (`2*N^2 - (2*N^2 - 3) = 3 => c_1^W(N) = -1/2`)
-- statement:
--   Theorem 1: Exact Wilson 1-plaquette `N^2` cancellation (`2*N^2 - (2*N^2 - 3) = 3 => c_1^W(N) = -1/2`)
--       and factorization `N^3 - 4*N^2 + N + 6 = (N-2)*(N-3)*(N+1)` across `N = 3..25`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HybridK4BurgersCerts.cert_thm1_wilson_univ_and_factor` from `src/lean/HybridK4BurgersCerts.lean` (`ARR-2026-3RK63CGPA18GDBJH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hybrid Exterior-Power Action No-Go Dichotomy, Global Nonlinear K_4 Coercivity on SU(N)^3, and Antipodal Cut-Locus Burgers Caustics in SU(2) Heat Flows", AIRR.SCIENCE record ARR-2026-3RK63CGPA18GDBJH, https://airr.science/papers/ARR-2026-3RK63CGPA18GDBJH/ (DOI: 10.5281/zenodo.24731451) — src/lean/HybridK4BurgersCerts.lean#L14-L21

import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts

theorem HybridK4BurgersCerts.cert_thm1_wilson_univ_and_factor :
    checkAllNat 23 (fun i =>
      let N := i + 3
      (2 * N * N == (2 * N * N - 3) + 3)
      && (N * N * N + N + 6 == 4 * N * N + (N - 2) * (N - 3) * (N + 1))) = true := by sorry
