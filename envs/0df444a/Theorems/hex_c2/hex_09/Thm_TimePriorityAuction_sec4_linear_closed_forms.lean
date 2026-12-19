-- Prove2me | Theorems.hex_c2.hex_09.Thm_TimePriorityAuction_sec4_linear_closed_forms
-- name    : TimePriorityAuction.sec4_linear_closed_forms
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:53.957996+00:00
-- url     : https://prove2.me/theorems/c20942f6-0a91-5ead-985f-c978f5aa7060
-- title:
--   Section 4 — linear costs: k* = (N−1)V/(N²C), K* = (N−1)V/(NC), u*_i = V/N², W* = V/N, R* = (N−1)V/N
-- statement:
--   Section 4 (arXiv:2512.10094v3, p. 14). Let $N\ge3$, $V,C>0$ and linear cost $Ck$. The baseline contest's symmetric equilibrium is $k^*=\frac{N-1}{N^2}\cdot\frac VC$ (a constant profile $k$ is an equilibrium iff $k=k^*$), and $K^*=Nk^*=\frac{N-1}N\cdot\frac VC$, $u_i^*=\frac VN-Ck^*=\frac V{N^2}$, $W^*=Nu_i^*=\frac VN$, $R^*=V-W^*=\frac{N-1}N\cdot V$.
--
--   Differences from the source:
--   - encoding: K*, u*_i, W*, R* as named quantities → N·k*, baselineValue at k*, N·baselineValue, V − N·baselineValue; reason: the paper's defining formulas (p. 14)
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
--   - encoding: pure-strategy Nash equilibrium → IsPureNE on the strategy set [0, ∞): no profitable unilateral deviation to any effort ≥ 0; reason: standard definition; global best response, as the paper's k_i ≥ 0 strategy space requires
-- source:
--   arXiv:2512.10094v3, Section 4 (linear-cost equilibrium closed forms), p. 14

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Section 4, linear-cost equilibrium closed forms** (arXiv:2512.10094v3, p. 14). With linear
cost `C · k` (`C > 0`): the baseline contest's symmetric equilibrium is
`k* = (N − 1)/N² · V/C` (and no other `k` is one), and at it
`K* = N k* = (N − 1)/N · V/C`, `u*_i = V/N − C k* = V/N²`, `W* = N u*_i = V/N`,
`R* = V − W* = (N − 1)/N · V`. -/
theorem sec4_linear_closed_forms (N : ℕ) (hN : 3 ≤ N) (V C : ℝ) (hV : 0 < V) (hC : 0 < C) :
    (∀ k : ℝ, IsSymBaselineNE N V (fun x => C * x) k ↔
      k = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) ∧
    ((N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) = ((N : ℝ) - 1) / N * (V / C) ∧
      baselineValue N V (fun x => C * x) (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) =
        V / N - C * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) ∧
      baselineValue N V (fun x => C * x) (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) =
        V / (N : ℝ) ^ 2 ∧
      (N : ℝ) * baselineValue N V (fun x => C * x) (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) =
        V / N ∧
      V - (N : ℝ) * baselineValue N V (fun x => C * x)
          (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) = ((N : ℝ) - 1) / N * V) := by sorry

end TimePriorityAuction
