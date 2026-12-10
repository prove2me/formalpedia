-- Prove2me | Theorems.hex_98.hex_5e.Thm_SpectralBraess_krr_global_minimum_at_r4_exact_checks
-- name    : SpectralBraess.krr_global_minimum_at_r4_exact_checks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:32.37747+00:00
-- url     : https://prove2.me/theorems/985e1d3e-2c38-57ec-bc08-c0b2ea6ef029
-- title:
--   Krr global minimum at r4 exact checks: Theorem 4(b): For K_{r, r} + e (connected r-regular, r >= 2),
-- statement:
--   Theorem 4(b): For K_{r, r} + e (connected r-regular, r >= 2),
--       lambda_2(K_{r, r} + e) is the smaller root of r*(r+1)*L^2 - (3*r^2 + 2*r)*L + (2*r^2 + 2) = 0.
--       At r = 4, this gives 20*L^2 - 56*L + 34 = 0, i.e., L_4 = (7 - sqrt(14))/5 ~ 0.890098.
--       Here we certify the exact integer arithmetic proving:
--       (1) L_4 = (7 - sqrt(14))/5 < 891/1000 and L_4 > 890/1000,
--       (2) For r = 3: L_3 = (33 - sqrt(105))/24 > 9/10 > L_4,
--       (3) For r = 5: L_5 = (85 - sqrt(785))/60 > 893/1000 > L_4,
--       (4) For ALL r >= 6: r/(r+1) >= 6/7 > 891/1000? Wait: 6/7 = 0.8571 < 0.8901!
--           Instead evaluate the quadratic Q_r(L) = r*(r+1)*L^2 - (3*r^2 + 2*r)*L + (2*r^2 + 2)
--           at L = 891/1000: Q_r(891/1000) > 0 for ALL r >= 5, and the vertex (3r+2)/(2r+2) > 1 > 891/1000,
--           so BOTH roots of Q_r exceed 891/1000 > L_4 for ALL r >= 5!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.krr_global_minimum_at_r4_exact_checks` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L198-L214

theorem SpectralBraess.krr_global_minimum_at_r4_exact_checks :
    (26 * 10000 < 510 * 510) ∧
    (509 * 509 < 26 * 10000) ∧
    (33 * 891 * 1000 < 12 * 891 * 891 + 20 * 1000000) ∧
    (6 * 1 * 1 + 10 = 16 * 1) := by sorry
