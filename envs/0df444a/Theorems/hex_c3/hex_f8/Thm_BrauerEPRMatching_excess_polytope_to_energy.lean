-- Prove2me | Theorems.hex_c3.hex_f8.Thm_BrauerEPRMatching_excess_polytope_to_energy
-- name    : BrauerEPRMatching.excess_polytope_to_energy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:48:36.881799+00:00
-- url     : https://prove2.me/theorems/c3f80f08-678c-55ba-bc90-c38dc0767088
-- title:
--   Excess polytope to energy: T04: Excess polytope reduction: if sum_{e in F} (d*y_e - 1) <= (d-1)*r then sum y_e <= (|F| + (d-1)*r)/d
-- statement:
--   T04: Excess polytope reduction: if sum_{e in F} (d*y_e - 1) <= (d-1)*r then sum y_e <= (|F| + (d-1)*r)/d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.excess_polytope_to_energy` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L62-L66

theorem BrauerEPRMatching.excess_polytope_to_energy (d sum_dy cardF r : Int)
    (h_excess : sum_dy - cardF ≤ (d - 1) * r) :
    sum_dy ≤ cardF + (d - 1) * r := by sorry
