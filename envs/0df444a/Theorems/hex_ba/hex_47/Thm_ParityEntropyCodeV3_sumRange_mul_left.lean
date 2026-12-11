-- Prove2me | Theorems.hex_ba.hex_47.Thm_ParityEntropyCodeV3_sumRange_mul_left
-- name    : ParityEntropyCodeV3.sumRange_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:51:21.051525+00:00
-- url     : https://prove2.me/theorems/ba473c38-6456-5ec5-bfcd-e7a6c44f7cb2
-- title:
--   Sum Range mul left (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.sumRange_mul_left` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L68-L74

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.sumRange_mul_left (m : Nat) (c : Int) (f : Nat -> Int) :
    sumRange m (fun x => c * f x) = c * sumRange m f := by sorry
