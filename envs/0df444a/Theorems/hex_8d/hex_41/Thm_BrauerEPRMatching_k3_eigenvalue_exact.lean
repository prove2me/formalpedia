-- Prove2me | Theorems.hex_8d.hex_41.Thm_BrauerEPRMatching_k3_eigenvalue_exact
-- name    : BrauerEPRMatching.k3_eigenvalue_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:50:13.464114+00:00
-- url     : https://prove2.me/theorems/8d41b274-8a6c-5f16-91db-54df751d29c0
-- title:
--   K3 eigenvalue exact: T14: Exact K_3 eigenvalue = d + 2 (both odd clique r=1 and Gram matrix 1 + 2/d)
-- statement:
--   T14: Exact K_3 eigenvalue = d + 2 (both odd clique r=1 and Gram matrix 1 + 2/d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.k3_eigenvalue_exact` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L160-L163

theorem BrauerEPRMatching.k3_eigenvalue_exact (d : Int) :
    (2 * 1 + 1) * (2 * 1 + d - 1) - (d - 1) = 2 * (d + 2) := by sorry
