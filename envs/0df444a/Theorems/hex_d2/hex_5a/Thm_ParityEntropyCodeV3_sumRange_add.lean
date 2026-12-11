-- Prove2me | Theorems.hex_d2.hex_5a.Thm_ParityEntropyCodeV3_sumRange_add
-- name    : ParityEntropyCodeV3.sumRange_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:51:10.779249+00:00
-- url     : https://prove2.me/theorems/d25afd89-ea70-50b7-9741-b8695d4b886c
-- title:
--   Sum Range add
-- statement:
--   ============================================================================ Helper Lemmas for Bitwise Algebra & Finite Sums ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.sumRange_add` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L62-L66

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.sumRange_add (m : Nat) (f g : Nat -> Int) :
    sumRange m (fun x => f x + g x) = sumRange m f + sumRange m g := by sorry
