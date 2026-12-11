-- Prove2me | Theorems.hex_64.hex_c0.Thm_ParityEntropyCodeV3_walsh_mul_eq_xor
-- name    : ParityEntropyCodeV3.walsh_mul_eq_xor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:57.634928+00:00
-- url     : https://prove2.me/theorems/64c0ac78-e014-5a74-a2d1-3c0936d009a2
-- title:
--   Walsh mul eq xor (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.walsh_mul_eq_xor` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L214-L250

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.walsh_mul_eq_xor (n S T x : Nat) :
    walsh n S x * walsh n T x = walsh n (S ^^^ T) x := by sorry
