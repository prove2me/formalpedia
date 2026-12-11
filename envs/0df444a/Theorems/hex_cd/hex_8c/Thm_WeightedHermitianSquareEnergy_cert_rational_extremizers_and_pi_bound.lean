-- Prove2me | Theorems.hex_cd.hex_8c.Thm_WeightedHermitianSquareEnergy_cert_rational_extremizers_and_pi_bound
-- name    : WeightedHermitianSquareEnergy.cert_rational_extremizers_and_pi_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:52:08.150897+00:00
-- url     : https://prove2.me/theorems/cd8c9b6e-a7d6-54eb-9da5-7fa9ac2d56e1
-- title:
--   Cert rational extremizers and pi bound: Zero-axiom certificate verifying exact rational parameters and `s^-` equalities
-- statement:
--   Zero-axiom certificate verifying exact rational parameters and `s^-` equalities
--       for the rational extremal family `K_{m^4 + 1}(1, m / (m^2 + 1))` at `m = 2..5`
--       (`n = 17, 82, 257, 626`), plus `pi^2 / 2 < (22/7)^2 / 2 = 242/49 < 5`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.cert_rational_extremizers_and_pi_bound` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L322-L336

theorem WeightedHermitianSquareEnergy.cert_rational_extremizers_and_pi_bound :
    -- m = 2 (n = 17, d = 16, b* = 2/5): s^- = 32/5 = 2*16/(4+1)
    (2 ^ 4 + 1 = 17 ∧ 2 * 16 = 32 ∧ 2 ^ 2 + 1 = 5 ∧ 4 * 25 + 15 * 4 = 32 * 5) ∧
    -- m = 3 (n = 82, d = 81, b* = 3/10): s^- = 162/10 = 81/5 = 2*81/(9+1)
    (3 ^ 4 + 1 = 82 ∧ 2 * 81 = 162 ∧ 3 ^ 2 + 1 = 10 ∧ 9 * 100 + 80 * 9 = 162 * 10) ∧
    -- m = 4 (n = 257, d = 256, b* = 4/17): s^- = 512/17 = 2*256/(16+1)
    (4 ^ 4 + 1 = 257 ∧ 2 * 256 = 512 ∧ 4 ^ 2 + 1 = 17 ∧ 16 * 289 + 255 * 16 = 512 * 17) ∧
    -- m = 5 (n = 626, d = 625, b* = 5/26): s^- = 1250/26 = 625/13
    (5 ^ 4 + 1 = 626 ∧ 2 * 625 = 1250 ∧ 5 ^ 2 + 1 = 26 ∧ 25 * 676 + 624 * 25 = 1250 * 26) ∧
    -- (22/7)^2 / 2 = 242/49 < 5  <=>  242 < 245
    (22 ^ 2 = 2 * 242 ∧ 242 < 5 * 49) := by sorry
