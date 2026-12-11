-- Prove2me | Theorems.hex_c0.hex_0c.Thm_ParityEntropyCodeV3_shift_add_pow2_low
-- name    : ParityEntropyCodeV3.shift_add_pow2_low
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:51:47.633482+00:00
-- url     : https://prove2.me/theorems/c00c31c3-0840-52de-be50-378f18408d6c
-- title:
--   Shift add pow2 low (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.shift_add_pow2_low` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L101-L111

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.shift_add_pow2_low (n x j : Nat) (hj : j < n) :
    ((x + 2 ^ n) >>> j) % 2 = (x >>> j) % 2 := by sorry
