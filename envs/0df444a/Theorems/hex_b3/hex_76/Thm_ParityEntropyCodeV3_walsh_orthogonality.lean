-- Prove2me | Theorems.hex_b3.hex_76.Thm_ParityEntropyCodeV3_walsh_orthogonality
-- name    : ParityEntropyCodeV3.walsh_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:54:28.019359+00:00
-- url     : https://prove2.me/theorems/b3765a54-17e5-5fd4-82f8-9828688fdd19
-- title:
--   Walsh orthogonality: (1.1) Complete Walsh orthogonality on the n-cube:
-- statement:
--   (1.1) Complete Walsh orthogonality on the n-cube:
--       sum_{x < 2^n} chi_S(x) * chi_T(x) = 2^n * delta_{S, T}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.walsh_orthogonality` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L371-L387

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.walsh_orthogonality (n S T : Nat) (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      if S == T then ((2 ^ n : Nat) : Int) else 0 := by sorry
