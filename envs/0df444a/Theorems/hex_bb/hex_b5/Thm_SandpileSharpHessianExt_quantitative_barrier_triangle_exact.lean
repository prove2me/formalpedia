-- Prove2me | Theorems.hex_bb.hex_b5.Thm_SandpileSharpHessianExt_quantitative_barrier_triangle_exact
-- name    : SandpileSharpHessianExt.quantitative_barrier_triangle_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:29.377963+00:00
-- url     : https://prove2.me/theorems/bbb5f116-891c-540d-8aa0-d0f27bfc1fa6
-- title:
--   Quantitative barrier triangle exact: Theorem 4.1 (Exact squared/rational algebraic core for both `M(r) < r^2` and `M(r) < r^2 / 4`):
-- statement:
--   Theorem 4.1 (Exact squared/rational algebraic core for both `M(r) < r^2` and `M(r) < r^2 / 4`):
--   1. Sharp threshold `M < r^2` yields a strictly positive triangle altitude `s = 1 > 0` (at refined scale `K = 2 r`)
--      satisfying `4 * M' < (2 * r' - s)^2` (proving non-emptiness of `T_r = {d > 0, y > 0, d + y <= 2r - 2 sqrt(M)}`).
--   2. Half-triangle corollary `4 * M < r^2` (`M < r^2 / 4`) implies `4 * M < (2 * r - s)^2` for EVERY `0 < s <= r`
--      (proving `T_r` contains the entire half-triangle `{d > 0, y > 0, d + y <= r}`).
--   3. For ANY `r, s, M` with `0 < s < 2 r` and `4 * M < (2 * r - s)^2`, there exist exact integer parameters
--      `S >= 1, c > 0, eps > 0` with `4 c + eps < S` (so `B_{c,eps} in P_2`) and `S * M < c * (2 r - s)^2`,
--      such that the barrier `P_s(d, y) = -c (d + y - s)^2 - eps d y` is `<= 0` on both axes `d = 0` and `y = 0`,
--      and strictly `< -S * M` everywhere on the hypotenuse `d >= 0, y >= 0, d + y = 2 r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.quantitative_barrier_triangle_exact` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L605-L700

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.quantitative_barrier_triangle_exact :
    -- (1) Sharp threshold M < r^2 implies nonempty triangle (at scale K = 2*r, s = 1 > 0):
    (∀ (r M : Int), 1 ≤ r → 0 ≤ M → M < r * r →
      let r' := 2 * r * r
      let M' := 4 * r * r * M
      0 < 2 * r' - 1 ∧ 4 * M' < (2 * r' - 1) * (2 * r' - 1)) ∧
    -- (2) Strengthened threshold M < r^2 / 4 implies half-triangle containment for all 0 < s <= r:
    (∀ (r M s : Int), 1 ≤ r → 0 ≤ M → 4 * M < r * r → 0 < s → s ≤ r →
      s < 2 * r ∧ 4 * M < (2 * r - s) * (2 * r - s)) ∧
    -- (3) For every s < 2*r with 4*M < (2*r - s)^2, an admissible P_2 barrier (4c+eps < S) separates the hypotenuse:
    (∀ (r M s : Int), 0 ≤ M → 0 < s → s < 2 * r → 4 * M < (2 * r - s) * (2 * r - s) →
      ∃ (S c ε : Int), 1 ≤ S ∧ 0 < c ∧ 0 < ε ∧ 4 * c + ε < S ∧
        (∀ d : Int, -c * (d - s) * (d - s) ≤ 0) ∧
        (∀ y : Int, -c * (y - s) * (y - s) ≤ 0) ∧
        (∀ d y : Int, 0 ≤ d → 0 ≤ y → d + y = 2 * r →
          -c * (d + y - s) * (d + y - s) - ε * d * y < -S * M)) := by sorry
