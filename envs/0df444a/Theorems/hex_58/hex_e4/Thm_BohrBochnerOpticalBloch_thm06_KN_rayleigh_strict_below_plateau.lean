-- Prove2me | Theorems.hex_58.hex_e4.Thm_BohrBochnerOpticalBloch_thm06_KN_rayleigh_strict_below_plateau
-- name    : BohrBochnerOpticalBloch.thm06_KN_rayleigh_strict_below_plateau
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:34:22.479721+00:00
-- url     : https://prove2.me/theorems/58e4b113-7314-54f5-939f-150f01a813c7
-- title:
--   Thm06 KN rayleigh strict below plateau: Theorem 6: Exact general-N K_N(gamma, 0) Rayleigh quotient strict bound on 0 <= gamma < 1:
-- statement:
--   Theorem 6: Exact general-N K_N(gamma, 0) Rayleigh quotient strict bound on 0 <= gamma < 1:
--       Writing gamma = p / q with 0 <= p < q (q > 0), the cleared numerator of
--       R_{P_0}(p/q) - (1/2 + 1/N^2) equals
--       (p - q) * ((N + 2) * p + N * (N - 1) * q) < 0 for all N >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm06_KN_rayleigh_strict_below_plateau` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L71-L97

theorem BohrBochnerOpticalBloch.thm06_KN_rayleigh_strict_below_plateau (N p q : Int)
    (hN : 2 <= N) (hp : 0 <= p) (hq : 0 < q) (hlt : p < q) :
    let num := N * (N * N - N + 3) * q * q + 2 * N * (N - 1) * p * q + (N + 2) * p * p -
               (N * N + 2) * (N * q * q + p * q)
    num = (p - q) * ((N + 2) * p + N * (N - 1) * q) /\ num < 0 := by sorry
