-- Prove2me | Theorems.hex_b3.hex_82.Thm_BrauerEPRMatching_odd_clique_fractional_excess
-- name    : BrauerEPRMatching.odd_clique_fractional_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:54:47.978467+00:00
-- url     : https://prove2.me/theorems/b3829eb5-7c0b-5d63-ae70-4965f3b65916
-- title:
--   Odd clique fractional excess: T31: Exact fractional-vs.-integral gap on K_{2r+1}: additive excess is (d - 1)/(2d)
-- statement:
--   T31: Exact fractional-vs.-integral gap on K_{2r+1}: additive excess is (d - 1)/(2d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.odd_clique_fractional_excess` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L309-L317

theorem BrauerEPRMatching.odd_clique_fractional_excess (r d : Int) :
    (2 * r + 1) * (2 * r + d - 1) - 2 * (r * (2 * r + d)) = d - 1 := by sorry
