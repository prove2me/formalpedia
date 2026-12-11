-- Prove2me | Theorems.hex_8a.hex_b5.Thm_WeightedHermitianSquareEnergy_cert_sharp_maxst_constants
-- name    : WeightedHermitianSquareEnergy.cert_sharp_maxst_constants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:52:14.888076+00:00
-- url     : https://prove2.me/theorems/8ab563ad-6ef3-52dd-b1a6-aeafeb7f482b
-- title:
--   Cert sharp maxst constants: Zero-axiom certificate verifying exact 5-decimal rounding windows for
-- statement:
--   Zero-axiom certificate verifying exact 5-decimal rounding windows for
--       `c*(n) = 2 / (sqrt(n - 1) + 1)` at `n = 3, 4, 5, 10, 17` and the
--       Ramanujan subcubic constant `2 / (2 sqrt(2) + 1) = (4 sqrt(2) - 2) / 7`:
--         * n = 3: 0.828425 < 2(sqrt(2) - 1) < 0.828435  (rounds to 0.82843)
--         * n = 4: 0.732045 < sqrt(3) - 1 < 0.732055     (rounds to 0.73205)
--         * n = 5, 10, 17: exact rational values 2/3, 1/2, 2/5
--         * Delta = 3: 0.522405 < (4 sqrt(2) - 2)/7 < 0.522415 (rounds to 0.52241).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.cert_sharp_maxst_constants` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L338-L354

theorem WeightedHermitianSquareEnergy.cert_sharp_maxst_constants :
    -- n = 3: 2*(sqrt(2) - 1) in (828425/10^6, 828435/10^6) <=> (2828425)^2 < 8 * (10^6)^2 < (2828435)^2
    ((2828425 : Nat) ^ 2 < 8 * 1000000 ^ 2 ∧ 8 * 1000000 ^ 2 < (2828435 : Nat) ^ 2) ∧
    -- n = 4: sqrt(3) - 1 in (732045/10^6, 732055/10^6) <=> (1732045)^2 < 3 * (10^6)^2 < (1732055)^2
    ((1732045 : Nat) ^ 2 < 3 * 1000000 ^ 2 ∧ 3 * 1000000 ^ 2 < (1732055 : Nat) ^ 2) ∧
    -- n = 5, 10, 17: exact d = r^2 and 2 / (r + 1) = p / q
    (4 = 2 ^ 2 ∧ 2 * 3 = 2 * (2 + 1) ∧ 9 = 3 ^ 2 ∧ 2 * 2 = 1 * (3 + 1) ∧ 16 = 4 ^ 2 ∧ 2 * 5 = 2 * (4 + 1)) ∧
    -- Delta = 3 Ramanujan bound (4*sqrt(2)-2)/7 in (522405/10^6, 522415/10^6) <=> (5656835)^2 < 32*(10^6)^2 < (5656905)^2
    ((5656835 : Nat) ^ 2 < 32 * 1000000 ^ 2 ∧ 32 * 1000000 ^ 2 < (5656905 : Nat) ^ 2) := by sorry
