-- Prove2me | Theorems.hex_4e.hex_45.Thm_ParityEntropyCodeV3_walsh_add_pow2
-- name    : ParityEntropyCodeV3.walsh_add_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:51.563519+00:00
-- url     : https://prove2.me/theorems/4e45d8ad-c511-58cc-85ef-62ff523c0409
-- title:
--   Walsh add pow2 (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.walsh_add_pow2` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L188-L198

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.walsh_add_pow2 (n S x : Nat) :
    walsh n S (x + 2 ^ n) = walsh n S x := by sorry
