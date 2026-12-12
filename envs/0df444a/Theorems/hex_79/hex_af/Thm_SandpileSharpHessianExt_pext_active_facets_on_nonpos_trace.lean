-- Prove2me | Theorems.hex_79.hex_af.Thm_SandpileSharpHessianExt_pext_active_facets_on_nonpos_trace
-- name    : SandpileSharpHessianExt.pext_active_facets_on_nonpos_trace
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:27.078614+00:00
-- url     : https://prove2.me/theorems/79af7ab5-3897-50d5-b180-b64ddfd52a4e
-- title:
--   Pext active facets on nonpos trace: Facet bookkeeping on the nontrivial half-space `{alpha + gamma <= 0}`:
-- statement:
--   Facet bookkeeping on the nontrivial half-space `{alpha + gamma <= 0}`:
--   from `3 alpha + gamma - 2 beta > -1` and `3 alpha + gamma + 2 beta >= -3` alone, both `alpha > -1`
--   (on `{alpha + gamma <= 0}`) and `gamma > -1/2` (whenever `alpha <= -1/2`) follow automatically,
--   leaving exactly four active outer boundary facets of `P_2^{ext, alpha} cap {alpha + gamma <= 0}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.pext_active_facets_on_nonpos_trace` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L446-L458

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.pext_active_facets_on_nonpos_trace
    (S α β γ : Int)
    (h_tr : α + γ ≤ 0)
    (h_ext_minus : -S < 3 * α + γ - 2 * β)
    (h_ext_plus : -3 * S ≤ 3 * α + γ + 2 * β) :
    (-S < α) ∧ (2 * α ≤ -S → -S < 2 * γ) := by sorry
