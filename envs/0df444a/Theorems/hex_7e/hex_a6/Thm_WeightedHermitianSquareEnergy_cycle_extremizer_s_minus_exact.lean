-- Prove2me | Theorems.hex_7e.hex_a6.Thm_WeightedHermitianSquareEnergy_cycle_extremizer_s_minus_exact
-- name    : WeightedHermitianSquareEnergy.cycle_extremizer_s_minus_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:52:02.417313+00:00
-- url     : https://prove2.me/theorems/7ea60fa4-4251-5c01-9c50-c823c3df9fe5
-- title:
--   Cycle extremizer s minus exact: Exact rational algebra for the Hamiltonian-path sharpness family
-- statement:
--   Exact rational algebra for the Hamiltonian-path sharpness family
--       `A_n^{cyc} = (2/3) J_n - (1/3) L(C_n)` (Theorem 1.2(c)):
--       for every `n >= 3`:
--         * `s^-(A_n^{cyc}) = (1/9) * tr(L(C_n)^2) = (1/9) * (6 n) = (2/3) n` (cleared: `9 * (2 n) = 3 * (6 n)`);
--         * `s^+(A_n^{cyc}) = (4/9) n^2 >= (2/3) n = s^-(A_n^{cyc})` (cleared: `6 n <= 4 n^2`);
--         * exact ratio `(2/3) n / (n - 1) > 2/3` (cleared: `2 (n - 1) < 2 n`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.cycle_extremizer_s_minus_exact` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L307-L316

theorem WeightedHermitianSquareEnergy.cycle_extremizer_s_minus_exact (n : Int) (hn : 3 <= n) :
    9 * (2 * n) = 3 * (6 * n) ∧ 6 * n <= 4 * (n * n) ∧ 2 * (n - 1) < 2 * n := by sorry
