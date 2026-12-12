-- Prove2me | Theorems.hex_ba.hex_38.Thm_SandpileSharpHessianExt_p2_contains_lambda_min_below_neg_one
-- name    : SandpileSharpHessianExt.p2_contains_lambda_min_below_neg_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:15.457619+00:00
-- url     : https://prove2.me/theorems/ba389ebc-0522-5c5b-b52f-0207a1af018d
-- title:
--   P2 contains lambda min below neg one: Explicit witness that `P_2` contains anisotropic matrices with `lambda_min < -1`:
-- statement:
--   Explicit witness that `P_2` contains anisotropic matrices with `lambda_min < -1`:
--   at scale `S = 2`, `B = [[0, -5/2], [-5/2, 4]]` (`alpha = 0, beta = -5, gamma = 8`) lies strictly inside `P_2`,
--   yet at `v = (2, 1)` its Rayleigh quotient obeys `v^T B v = -6 < -5 = -||v||^2`, proving `lambda_min(B) < -1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.p2_contains_lambda_min_below_neg_one` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L337-L347

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.p2_contains_lambda_min_below_neg_one :
    let S : Int := 2
    let α : Int := 0
    let β : Int := -5
    let γ : Int := 8
    (-S < 2 * α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β) ∧
    (α * 2 * 2 + 2 * β * 2 * 1 + γ * 1 * 1 < -S * (2 * 2 + 1 * 1)) := by sorry
