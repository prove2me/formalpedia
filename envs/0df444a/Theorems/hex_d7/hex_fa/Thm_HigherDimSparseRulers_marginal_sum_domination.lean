-- Prove2me | Theorems.hex_d7.hex_fa.Thm_HigherDimSparseRulers_marginal_sum_domination
-- name    : HigherDimSparseRulers.marginal_sum_domination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:37:04.000871+00:00
-- url     : https://prove2.me/theorems/d7fae91f-e90e-52dc-9495-daa9d2d081cf
-- title:
--   Marginal sum domination: ! ## 4. Marginal Projection Monotonicity
-- statement:
--   ! ## 4. Marginal Projection Monotonicity
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.marginal_sum_domination` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L124-L138

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.marginal_sum_domination (n : Nat) (g : Nat → Nat)
    (hg : ∀ i, i < n → 1 ≤ g i) :
    n ≤ (List.range n).foldl (fun acc i => acc + g i) 0 := by sorry
