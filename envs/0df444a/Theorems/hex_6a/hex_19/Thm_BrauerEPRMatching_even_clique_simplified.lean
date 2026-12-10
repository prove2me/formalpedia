-- Prove2me | Theorems.hex_6a.hex_19.Thm_BrauerEPRMatching_even_clique_simplified
-- name    : BrauerEPRMatching.even_clique_simplified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:54:36.470289+00:00
-- url     : https://prove2.me/theorems/6a1902ff-d82d-5795-820c-e1334287b9c8
-- title:
--   Even clique simplified: T09: Exact even clique simplified form: 2r(2r + d - 2) = 2*(m + (d-1)*r)
-- statement:
--   T09: Exact even clique simplified form: 2r(2r + d - 2) = 2*(m + (d-1)*r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.even_clique_simplified` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L105-L123

theorem BrauerEPRMatching.even_clique_simplified (r d : Int) :
    2 * r * (2 * r + d - 2) = 2 * (r * (2 * r - 1) + (d - 1) * r) := by sorry
