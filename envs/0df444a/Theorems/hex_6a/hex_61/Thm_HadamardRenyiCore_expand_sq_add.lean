-- Prove2me | Theorems.hex_6a.hex_61.Thm_HadamardRenyiCore_expand_sq_add
-- name    : HadamardRenyiCore.expand_sq_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:33:29.405359+00:00
-- url     : https://prove2.me/theorems/6a61717c-65fb-577f-8681-6bcc58968a69
-- title:
--   Expand sq add (ARR-2026-0HWK09032Q996SP0)
-- statement:
--   Formalized theorem `HadamardRenyiCore.expand_sq_add` from **Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Phase Transition at alpha_c(N)** (`ARR-2026-0HWK09032Q996SP0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L37-L40

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.expand_sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by sorry
