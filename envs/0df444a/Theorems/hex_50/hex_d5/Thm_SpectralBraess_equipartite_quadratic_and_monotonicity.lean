-- Prove2me | Theorems.hex_50.hex_d5.Thm_SpectralBraess_equipartite_quadratic_and_monotonicity
-- name    : SpectralBraess.equipartite_quadratic_and_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:50.465887+00:00
-- url     : https://prove2.me/theorems/50d5979f-b28a-5ff9-b08e-3844a0314c37
-- title:
--   Equipartite quadratic and monotonicity: Theorem 5.1(b) Complete Equipartite Quotient Quadratic & Monotonicity Identity:
-- statement:
--   Theorem 5.1(b) Complete Equipartite Quotient Quadratic & Monotonicity Identity:
--       For any complete k-partite equipartite graph K_{m,...,m} (k >= 2, m >= 2, r = (k-1)*m) plus
--       a single edge e inside one part, the block-constant quotient condition
--         2*(r+1)*(1-lam) + (r*(1-lam) + (m-2))*(r - (r+1)*lam) = 0
--       expands identically to
--         Q_{r,m}(lam) := r*(r+1)*lam^2 - (r^2 + 2*(r+1) + (r+1)*(r+m-2))*lam + (2*(r+1) + r*(r+m-2)) = 0,
--       and its difference from the bipartite K_{r,r}+e quadratic Q_{r,r}(lam) = r*(r+1)*lam^2 - (3*r^2+2*r)*lam + (2*r^2+2)
--       factors identically as
--         Q_{r,m}(lam) - Q_{r,r}(lam) = (r - m) * ((r + 1) * lam - r).
--       Since r = (k-1)*m > m for all k >= 3 and lambda_2(K_{r,r}+e) > r/(r+1), we immediately obtain
--       Q_{r,m}(lambda_2(K_{r,r}+e)) > 0 > 2 - m = Q_{r,m}(1) (for m >= 3), proving
--       lambda_2(K_{m,...,m} + e) > lambda_2(K_{r,r} + e) strictly for all k >= 3!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.equipartite_quadratic_and_monotonicity` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L276-L319

theorem SpectralBraess.equipartite_quadratic_and_monotonicity (r m lam : Int) :
    (2 * (r + 1) * (1 - lam) + (r * (1 - lam) + (m - 2)) * (r - (r + 1) * lam) =
      r * (r + 1) * (lam * lam) - (r * r + 2 * (r + 1) + (r + 1) * (r + m - 2)) * lam +
      (2 * (r + 1) + r * (r + m - 2))) ∧
    ((r * (r + 1) * (lam * lam) - (r * r + 2 * (r + 1) + (r + 1) * (r + m - 2)) * lam +
      (2 * (r + 1) + r * (r + m - 2))) -
     (r * (r + 1) * (lam * lam) - (3 * r * r + 2 * r) * lam + (2 * r * r + 2)) =
      (r - m) * ((r + 1) * lam - r)) := by sorry
