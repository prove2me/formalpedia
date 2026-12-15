-- Prove2me | Theorems.hex_9e.hex_8c.Thm_P06MomentTheorem
-- name    : P06MomentTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:14:19.198309+00:00
-- url     : https://prove2.me/theorems/9e8c66c1-1114-5413-8e06-b959525b9fd0
-- title:
--   Exact cubic moment extremum at every admissible mass
-- statement:
--   For positive H and M and every mass $0\le T\le 2MH$, consider integrable real densities on $[-H,H]$ with $|f|\le M$, $\int |f|=T$, and vanishing moments of orders 0, 1, and 2. Then the maximum of $|\int x^3f(x)\,dx|$ is exactly $H^3T/4-H^2T^2/(16M)$. This is an attained bound on the entire closed mass range.
-- source:
--   P06, continuous moment model, 12 December 2026, cubic saturation bands, 17:48 and 19:38 UTC.

import Definitions.hex_ff.hex_be.Def_P06MomentResult

theorem P06MomentTheorem : ∀ H M T : ℝ, 0 < H → 0 < M → 0 ≤ T → T ≤ 2*M*H → CubicBox.Sharp H M T := by sorry
