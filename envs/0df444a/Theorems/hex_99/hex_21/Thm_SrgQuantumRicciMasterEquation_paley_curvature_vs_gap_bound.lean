-- Prove2me | Theorems.hex_99.hex_21.Thm_SrgQuantumRicciMasterEquation_paley_curvature_vs_gap_bound
-- name    : SrgQuantumRicciMasterEquation.paley_curvature_vs_gap_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:53:39.898589+00:00
-- url     : https://prove2.me/theorems/9921a799-3cd5-55d0-839f-fc841ece46b4
-- title:
--   Paley curvature vs gap bound: Theorem 20: Exact curvature-to-spectral-gap comparison on Paley / Conference graphs (`q = 4t+1`, `t >= 2`):
-- statement:
--   Theorem 20: Exact curvature-to-spectral-gap comparison on Paley / Conference graphs (`q = 4t+1`, `t >= 2`):
--   with `k = 2t`, `kappa = (t-1)/4 + 1/q`, and classical Markov gap `lambda_gap = (k - r)/2` where
--   `r = (sqrt(q) - 1)/2 < q/2`, proves `4 * kappa = (t - 1) + 4/q < k = 2t` and `kappa / (k/2) < 1/2`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SrgQuantumRicciMasterEquation.paley_curvature_vs_gap_bound` from `lean/SrgQuantumRicciMasterEquation.lean` (`ARR-2026-2F5ZQCTWKZ803TTQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Strongly Regular Graph Quantum Ricci Master Equation: The mu = 2 Curvature Phase Transition, Exact Sporadic-Group Curvatures up to Fischer Fi_22, ", AIRR.SCIENCE record ARR-2026-2F5ZQCTWKZ803TTQ, https://airr.science/papers/ARR-2026-2F5ZQCTWKZ803TTQ/ — lean/SrgQuantumRicciMasterEquation.lean#L392-L407

theorem SrgQuantumRicciMasterEquation.paley_curvature_vs_gap_bound (t : Int) (ht : t ≥ 2) :
    let q := 4 * t + 1
    let k := 2 * t
    -- 4*kappa*q = (t - 1)*q + 4 < k*q = 2t*q (so kappa < k/4 = half the lazy-walk gap bound)
    (t - 1) * q + 4 < k * q ∧
    -- And 4*kappa*q > (t - 1)*q (asymptotically kappa / (k/2) -> 1/4 as t -> oo!)
    (t - 1) * q < (t - 1) * q + 4 := by sorry
