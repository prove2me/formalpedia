-- Prove2me | Theorems.hex_65.hex_b4.Thm_BrauerEPRMatching_mul_reassoc4
-- name    : BrauerEPRMatching.mul_reassoc4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:48:01.824333+00:00
-- url     : https://prove2.me/theorems/65b4543d-6b0a-593b-98e8-0a82c8dc1509
-- title:
--   Mul reassoc4 (ARR-2026-6801D2BV4F822BHZ)
-- statement:
--   Formalized theorem `BrauerEPRMatching.mul_reassoc4` from **The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension Triangle Protection, and All-d Beyond-Half Approximations** (`ARR-2026-6801D2BV4F822BHZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L19-L22

theorem BrauerEPRMatching.mul_reassoc4 (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by sorry
