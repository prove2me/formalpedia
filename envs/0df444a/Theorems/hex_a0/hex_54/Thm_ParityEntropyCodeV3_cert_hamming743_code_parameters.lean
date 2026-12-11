-- Prove2me | Theorems.hex_a0.hex_54.Thm_ParityEntropyCodeV3_cert_hamming743_code_parameters
-- name    : ParityEntropyCodeV3.cert_hamming743_code_parameters
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:28.362662+00:00
-- url     : https://prove2.me/theorems/a0543b7f-4897-5c12-9b2d-a4cefd72f3f7
-- title:
--   Cert hamming743 code parameters: (Cert 1) Kernel verification of the [7, 4, 3] Hamming code over all 128 states:
-- statement:
--   (Cert 1) Kernel verification of the [7, 4, 3] Hamming code over all 128 states:
--       |C| = 16, minimum weight d(C) = 3 >= 2, all 7 nonzero dual codewords have exact weight 4
--       AND are strictly orthogonal to every codeword of isHamming743 (linking duals directly to C
--       inside the Lean kernel!), forcing exact 3-wise marginal uniformity M_3(mu_{C,t}) = M_3(u).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.cert_hamming743_code_parameters` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L958-L970

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.cert_hamming743_code_parameters :
    ((List.range 128).filter isHamming743).length = 16 ∧
    (((List.range 128).filter (fun x => isHamming743 x && x != 0)).all
      (fun x => 3 ≤ popcount 7 x)) = true ∧
    (hamming743Duals.all (fun c => popcount 7 c == 4)) = true ∧
    (hamming743Duals.all (fun c =>
      ((List.range 128).filter isHamming743).all (fun x => (popcount 7 (x &&& c)) % 2 == 0))) = true ∧
    (7 * (2 - 1) = 7 ∧ 2 * (2 - 1) + 1 * 8 = 10) := by sorry
