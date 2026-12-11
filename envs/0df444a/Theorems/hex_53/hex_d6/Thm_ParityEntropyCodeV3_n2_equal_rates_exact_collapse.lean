-- Prove2me | Theorems.hex_53.hex_d6.Thm_ParityEntropyCodeV3_n2_equal_rates_exact_collapse
-- name    : ParityEntropyCodeV3.n2_equal_rates_exact_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:09.866824+00:00
-- url     : https://prove2.me/theorems/53d63115-8dc5-5c96-b575-305d97662d9c
-- title:
--   N2 equal rates exact collapse: (1.8) Exact n = 2 equal-rates collapse:
-- statement:
--   (1.8) Exact n = 2 equal-rates collapse:
--       When R = 2m, the discriminant (R - 2m)^2 q^2 + 4 p^2 m(R - m) = (2 m |p|)^2 is a perfect
--       square, so lamQ = m * (q - |p|), i.e. gap_{(m,m)}(t) = m * (1 - |t|) identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.n2_equal_rates_exact_collapse` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L584-L596

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.n2_equal_rates_exact_collapse (m q p : Int) (hm : 0 < m)
    (hp_abs : 0 ≤ p) (hpq : p < q) :
    let R := 2 * m
    let lamQ := m * (q - p)
    ((R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m) = (2 * m * p) * (2 * m * p)) ∧
    (lamQ * lamQ - q * R * lamQ + (q * q - p * p) * m * (R - m) = 0) ∧
    (2 * lamQ ≤ q * R) ∧ (0 < lamQ) := by sorry
