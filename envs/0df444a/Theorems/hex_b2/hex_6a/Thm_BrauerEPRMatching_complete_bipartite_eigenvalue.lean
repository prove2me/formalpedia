-- Prove2me | Theorems.hex_b2.hex_6a.Thm_BrauerEPRMatching_complete_bipartite_eigenvalue
-- name    : BrauerEPRMatching.complete_bipartite_eigenvalue
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:49:40.506244+00:00
-- url     : https://prove2.me/theorems/b26a9210-18f1-515c-a697-a212d2b38de4
-- title:
--   Complete bipartite eigenvalue: T11: Exact complete bipartite K_{a,b} matching-superposition eigenvalue (a <= b):
-- statement:
--   T11: Exact complete bipartite K_{a,b} matching-superposition eigenvalue (a <= b):
--       a * (d + (b - a) + (a - 1)) = a * b + (d - 1) * a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.complete_bipartite_eigenvalue` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L143-L148

theorem BrauerEPRMatching.complete_bipartite_eigenvalue (a b d : Int) :
    a * (d + (b - a) + (a - 1)) = a * b + (d - 1) * a := by sorry
