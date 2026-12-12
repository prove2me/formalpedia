-- Prove2me | Theorems.hex_64.hex_7c.Thm_SandpileSharpHessianExt_isotropic_p2_threshold_sharp
-- name    : SandpileSharpHessianExt.isotropic_p2_threshold_sharp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:18.122025+00:00
-- url     : https://prove2.me/theorems/647c9cb5-1f95-52f8-8d94-369b598ddee6
-- title:
--   Isotropic p2 threshold sharp: Theorem 2.1(iii) (Exact sharpness of the isotropic `lambda < 1/2` threshold for membership in `P_2`):
-- statement:
--   Theorem 2.1(iii) (Exact sharpness of the isotropic `lambda < 1/2` threshold for membership in `P_2`):
--   Part 1 (Sufficiency): If `2 * lam < S` (`lam < 1/2`) and `B = (alpha, beta, gamma)` satisfies the universal
--   isotropic lower bound `v^T B v >= -lam ||v||^2` for all `v in Z^2` together with `(1,-1) B (1,-1)^T > 0`,
--   then `B in P_2`.
--   Part 2 (Sharpness at `lambda = 1/2`): For every even scale `S = 2 * k` (`k >= 1`, `lam = k`, so `2 * lam = S`),
--   the diagonal matrix `B = diag(-1/2, 1)` (`alpha = -k, beta = 0, gamma = 2 * k`) satisfies `v^T B v >= -lam ||v||^2`
--   for all `v in Z^2` and `(1,-1) B (1,-1)^T > 0`, yet violates `alpha > -1/2` (`B notin P_2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.isotropic_p2_threshold_sharp` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L292-L335

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.isotropic_p2_threshold_sharp :
    (∀ (S lam α β γ : Int), 1 ≤ S → 2 * lam < S →
      (∀ v1 v2 : Int, -lam * (v1 * v1 + v2 * v2) ≤ α * v1 * v1 + 2 * β * v1 * v2 + γ * v2 * v2) →
      0 < α + γ - 2 * β →
      (-S < 2 * α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β)) ∧
    (∀ (k : Int), 1 ≤ k →
      let S := 2 * k
      let lam := k
      let α := -k
      let β : Int := 0
      let γ := 2 * k
      (2 * lam = S) ∧
      (∀ v1 v2 : Int, -lam * (v1 * v1 + v2 * v2) ≤ α * v1 * v1 + 2 * β * v1 * v2 + γ * v2 * v2) ∧
      (0 < α + γ - 2 * β) ∧
      ¬(-S < 2 * α)) := by sorry
