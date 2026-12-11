-- Prove2me | Theorems.hex_5f.hex_04.Thm_ParityEntropyCodeV3_sumRange_split_pow2
-- name    : ParityEntropyCodeV3.sumRange_split_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:51:41.709671+00:00
-- url     : https://prove2.me/theorems/5f048cc7-81d4-5e28-8846-96767b3a1d45
-- title:
--   Sum Range split pow2 (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.sumRange_split_pow2` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L84-L99

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.sumRange_split_pow2 (n : Nat) (f : Nat -> Int) :
    sumRange (2 ^ (n + 1)) f =
      sumRange (2 ^ n) f + sumRange (2 ^ n) (fun x => f (x + 2 ^ n)) := by sorry
