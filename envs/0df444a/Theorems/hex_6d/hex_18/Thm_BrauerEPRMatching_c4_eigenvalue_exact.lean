-- Prove2me | Theorems.hex_6d.hex_18.Thm_BrauerEPRMatching_c4_eigenvalue_exact
-- name    : BrauerEPRMatching.c4_eigenvalue_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:50:07.291063+00:00
-- url     : https://prove2.me/theorems/6d18424b-8ed4-5627-ba78-84c5a3bc711a
-- title:
--   C4 eigenvalue exact: T13: Exact C_4 = K_{2,2} eigenvalue: 2*(2 + d - 1) = 4 + 2*(d - 1)
-- statement:
--   T13: Exact C_4 = K_{2,2} eigenvalue: 2*(2 + d - 1) = 4 + 2*(d - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.c4_eigenvalue_exact` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L155-L158

theorem BrauerEPRMatching.c4_eigenvalue_exact (d : Int) :
    2 * (d + (2 - 2) + (2 - 1)) = 4 + (d - 1) * 2 := by sorry
