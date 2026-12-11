-- Prove2me | Theorems.hex_c4.hex_19.Thm_HigherDimSparseRulers_exponential_decay_monotone
-- name    : HigherDimSparseRulers.exponential_decay_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:38:53.726924+00:00
-- url     : https://prove2.me/theorems/c41925c2-9279-5bca-b9b1-3b539e5fe5fe
-- title:
--   Exponential decay monotone: For every `m ≥ 4`, `2 * (1000/1217)^m < 1`, certifying that for EVERY fixed block
-- statement:
--   For every `m ≥ 4`, `2 * (1000/1217)^m < 1`, certifying that for EVERY fixed block
--   dimension `k ≥ 1`, `c_{m*k} / c_k^m ≤ √2 * (1000/1217)^(m/2) → 0` exponentially!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.exponential_decay_monotone` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L99-L120

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.exponential_decay_monotone (m : Nat) (hm : 4 ≤ m) :
    2 * (1000 : Nat) ^ m < (1217 : Nat) ^ m := by sorry
