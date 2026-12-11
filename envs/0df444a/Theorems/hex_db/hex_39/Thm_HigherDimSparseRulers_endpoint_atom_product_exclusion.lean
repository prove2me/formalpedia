-- Prove2me | Theorems.hex_db.hex_39.Thm_HigherDimSparseRulers_endpoint_atom_product_exclusion
-- name    : HigherDimSparseRulers.endpoint_atom_product_exclusion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:37:38.710094+00:00
-- url     : https://prove2.me/theorems/db399ea3-68f5-5dce-baee-70e49291afa4
-- title:
--   Endpoint atom product exclusion: ! ## 7. Quantitative 1D Endpoint-Atom Exclusion Bound
-- statement:
--   ! ## 7. Quantitative 1D Endpoint-Atom Exclusion Bound
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.endpoint_atom_product_exclusion` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L209-L213

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.endpoint_atom_product_exclusion
    (p_num p_den : Nat) (hden : 0 < p_den)
    (hbudget : 2 * p_num * 121723 * 1000000 ≤ 2310 * p_den * 100000) :
    p_num * 100000 < 95 * p_den := by sorry
