-- Prove2me | Theorems.hex_8a.hex_0f.Thm_BrauerEPRMatching_k3_cubic_factor_epr
-- name    : BrauerEPRMatching.k3_cubic_factor_epr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:50:53.89228+00:00
-- url     : https://prove2.me/theorems/8a0ff977-7a97-5217-994e-8e1b9a07be1a
-- title:
--   K3 cubic factor epr: T19: Exact factorization of K_3 cubic at c = 1: lam^3 - 3*lam - 2 = (lam - 2)*(lam + 1)^2
-- statement:
--   T19: Exact factorization of K_3 cubic at c = 1: lam^3 - 3*lam - 2 = (lam - 2)*(lam + 1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.k3_cubic_factor_epr` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L190-L199

theorem BrauerEPRMatching.k3_cubic_factor_epr (x : Int) :
    x * x * x - 3 * x - 2 = (x - 2) * ((x + 1) * (x + 1)) := by sorry
