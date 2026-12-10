-- Prove2me | Theorems.hex_9d.hex_48.Thm_BrauerEPRMatching_expand_sq_diff
-- name    : BrauerEPRMatching.expand_sq_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:54:09.058199+00:00
-- url     : https://prove2.me/theorems/9d48d611-2a59-505e-bba8-015a5609953b
-- title:
--   Expand sq diff (ARR-2026-6801D2BV4F822BHZ)
-- statement:
--   Formalized theorem `BrauerEPRMatching.expand_sq_diff` from **The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension Triangle Protection, and All-d Beyond-Half Approximations** (`ARR-2026-6801D2BV4F822BHZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L24-L33

theorem BrauerEPRMatching.expand_sq_diff (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y)
      = (a * a) * (x * x) - (2 * (a * b)) * (x * y) + (b * b) * (y * y) := by sorry
