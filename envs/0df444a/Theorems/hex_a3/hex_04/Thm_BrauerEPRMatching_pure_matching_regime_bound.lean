-- Prove2me | Theorems.hex_a3.hex_04.Thm_BrauerEPRMatching_pure_matching_regime_bound
-- name    : BrauerEPRMatching.pure_matching_regime_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:52:30.821575+00:00
-- url     : https://prove2.me/theorems/a3040d17-8d62-54e2-9830-1301ff72196d
-- title:
--   Pure matching regime bound: T24: Pure matching bound when r >= 1/(d+1):
-- statement:
--   T24: Pure matching bound when r >= 1/(d+1):
--       2*(r_den + (d^2 - 1)*r_num) >= (d + 1)*(r_den + (d - 1)*r_num).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.pure_matching_regime_bound` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L247-L266

theorem BrauerEPRMatching.pure_matching_regime_bound (d r_num r_den : Int)
    (hd : 2 ≤ d) (hr : r_den ≤ r_num * (d + 1)) :
    (d + 1) * (r_den + (d - 1) * r_num) ≤ 2 * (r_den + (d * d - 1) * r_num) := by sorry
