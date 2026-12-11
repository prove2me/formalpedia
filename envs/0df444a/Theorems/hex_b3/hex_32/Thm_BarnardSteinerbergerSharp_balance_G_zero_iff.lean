-- Prove2me | Theorems.hex_b3.hex_32.Thm_BarnardSteinerbergerSharp_balance_G_zero_iff
-- name    : BarnardSteinerbergerSharp.balance_G_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:45:11.112815+00:00
-- url     : https://prove2.me/theorems/b3324de5-330c-5010-9241-b9920a18d7c2
-- title:
--   Balance G zero iff
-- statement:
--   Exact stationarity G(t) = 0 <=> lam*I2 = mu*I1 (cleared by 2*omega^2*(1+t^2)): 2*omega^2*(1+t^2)*(lam*I2) = omega*(1 + 2*t^2) 2*omega^2*(1+t^2)*(mu*I1)  = 4 * P * Q
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.balance_G_zero_iff` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L370-L372

theorem BarnardSteinerbergerSharp.balance_G_zero_iff (om one_p_2t2 P Q : Int) :
    om * one_p_2t2 - 4 * P * Q = 0 ↔ om * one_p_2t2 = 4 * P * Q := by sorry
