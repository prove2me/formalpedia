-- Prove2me | Theorems.hex_98.hex_ea.Thm_BrauerEPRMatching_odd_clique_casimir_exact
-- name    : BrauerEPRMatching.odd_clique_casimir_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:54:42.265572+00:00
-- url     : https://prove2.me/theorems/98ea82ce-d196-5859-aeab-b1b4137ffaa8
-- title:
--   Odd clique casimir exact: T10: Exact odd clique K_{2r+1} Casimir formula (k_min = 1, C_2 = d-1):
-- statement:
--   T10: Exact odd clique K_{2r+1} Casimir formula (k_min = 1, C_2 = d-1):
--       (2r+1)(2r+d-1) - (d-1) = 2*(r(2r+1) + (d-1)*r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.odd_clique_casimir_exact` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L125-L141

theorem BrauerEPRMatching.odd_clique_casimir_exact (r d : Int) :
    (2 * r + 1) * (2 * r + d - 1) - (d - 1) = 2 * (r * (2 * r + 1) + (d - 1) * r) := by sorry
