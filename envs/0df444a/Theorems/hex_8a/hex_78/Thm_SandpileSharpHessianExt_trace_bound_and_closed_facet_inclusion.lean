-- Prove2me | Theorems.hex_8a.hex_78.Thm_SandpileSharpHessianExt_trace_bound_and_closed_facet_inclusion
-- name    : SandpileSharpHessianExt.trace_bound_and_closed_facet_inclusion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:21.502794+00:00
-- url     : https://prove2.me/theorems/8a780734-9173-5629-8a60-dd42757eb5ee
-- title:
--   Trace bound and closed facet inclusion: Theorem 3.1(i) (Automatic trace bound & closed-facet inclusion):
-- statement:
--   Theorem 3.1(i) (Automatic trace bound & closed-facet inclusion):
--   (1) `alpha + gamma + 2 beta > -2` and `alpha + gamma - 2 beta > 0` automatically imply `alpha + gamma > -1`
--       (so at most one of `alpha, gamma` can ever be `<= -1/2`, and on the symmetric slice `alpha = gamma`
--       the bound `alpha = gamma > -1/2` is redundant).
--   (2) On the boundary facet `alpha = -1/2` (`2 * alpha = -S`), `gamma > -1/2` and the two diagonal bounds
--       automatically satisfy ALL six hypotheses of `extended_asymmetric_polytope_impossibility`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.trace_bound_and_closed_facet_inclusion` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L430-L444

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.trace_bound_and_closed_facet_inclusion
    (S α β γ : Int) (hS : 1 ≤ S)
    (h_diag_plus : -2 * S < α + γ + 2 * β)
    (h_diag_minus : 0 < α + γ - 2 * β) :
    (-S < α + γ) ∧
    (2 * α = -S → (-S < α) ∧ (-S < 3 * α + γ - 2 * β) ∧ (-3 * S ≤ 3 * α + γ + 2 * β)) := by sorry
