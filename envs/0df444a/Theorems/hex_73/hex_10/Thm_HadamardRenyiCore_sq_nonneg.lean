-- Prove2me | Theorems.hex_73.hex_10.Thm_HadamardRenyiCore_sq_nonneg
-- name    : HadamardRenyiCore.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:32:54.64615+00:00
-- url     : https://prove2.me/theorems/731013cc-9fce-57d6-ba3c-b77f8bf1cfcb
-- title:
--   Sq nonneg: ! ### Private algebraic helper lemmas
-- statement:
--   ! ### Private algebraic helper lemmas
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.sq_nonneg` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L15-L21

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
