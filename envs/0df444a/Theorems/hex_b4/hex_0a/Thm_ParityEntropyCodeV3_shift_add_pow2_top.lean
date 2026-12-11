-- Prove2me | Theorems.hex_b4.hex_0a.Thm_ParityEntropyCodeV3_shift_add_pow2_top
-- name    : ParityEntropyCodeV3.shift_add_pow2_top
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:51:55.526049+00:00
-- url     : https://prove2.me/theorems/b40a5099-f93d-5172-ad7d-31d240097548
-- title:
--   Shift add pow2 top (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.shift_add_pow2_top` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L113-L121

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.shift_add_pow2_top (n x : Nat) (hx : x < 2 ^ n) :
    ((x + 2 ^ n) >>> n) % 2 = 1 := by sorry
