-- Prove2me | Theorems.hex_d6.hex_8b.Thm_InterdepComplexity_theorem_1_dp
-- name    : InterdepComplexity.theorem_1_dp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:33:25.426352+00:00
-- url     : https://prove2.me/theorems/d68b6485-edd8-5318-bfa8-e6e826f8919d
-- title:
--   Proof of Theorem 1: the DP over predecessors and the min-reduction of $R^*_V, R^*_C, R^*_D$
-- statement:
--   The dynamic program in the proof of Theorem 1 for two agents, and the reduction of the three optimal-ratio formulas to one minimum per profile.
--
--   Let $n=2$ and fix signal orders $\sigma$. Write $a\prec b$ when $a\neq b$ and $b$ can be reached from $a$ along one or more arcs $a\to b$ of the constraint graph of $x_1$. Agents $1$ and $2$ have ratios $\rho_1,\rho_2$, and $f$ is the conflict function, with $f(1,1)=1$ and otherwise
--
--   $$f(u,v)=\frac{uv-1}{u+v-2}.$$
--
--   1. **DP recurrence.** For any function $g$ on profiles and any profile $b$, let $\mathrm{DP}(b)=\min\{g(a) : a=b \text{ or } a\prec b\}$. Then
--   $$\mathrm{DP}(b)=\min\Big(\{g(b)\}\cup\{\mathrm{DP}(a) : a\to b \text{ is an arc},\ a\neq b\}\Big).$$
--
--   2. **Deterministic ratio.** If every $\rho_i(s)>0$, write $m(b)=\min_{a\prec b}\rho_2(a)$ for each profile $b$ that has a predecessor. Then
--   $$\max\Big(1,\max_{a\prec b}\min\Big(\tfrac1{\rho_2(a)},\tfrac1{\rho_1(b)}\Big)\Big)=\max\Big(1,\max_{b}\min\Big(\tfrac1{m(b)},\tfrac1{\rho_1(b)}\Big)\Big).$$
--
--   3. **Randomized value ratio.** If every $\rho_i(s)\in(0,1]$, then
--   $$\max\Big(1,\max_{a\prec b}\frac1{f(\rho_2(a),\rho_1(b))}\Big)=\max\Big(1,\max_{b}\frac{1}{f(m(b),\rho_1(b))}\Big).$$
--
--   4. **Randomized cost ratio.** If every $\rho_i(s)\in(0,1]$, then
--   $$\max\Big(1,\max_{a\prec b}f\Big(\tfrac1{\rho_2(a)},\tfrac1{\rho_1(b)}\Big)\Big)=\max\Big(1,\max_{b}f\Big(\tfrac1{m(b)},\tfrac1{\rho_1(b)}\Big)\Big).$$
--
--   In items 2–4, the maximum on the right is over the profiles $b$ that have at least one predecessor.
--
--   The left-hand sides of items 2–4 are the explicit formulas for $R^*_D$, $R^*_V$ and $R^*_C$ from the proof of Theorem 1. The paper notes that $f$ and $\min$ are non-decreasing in each coordinate. Hence for each $b$ only the smallest $\rho_2$ over its predecessors matters, and item 1 computes that minimum in one pass along a topological order. This is the step that brings the computation of the ratios down to $O(N)$ once the graph is built.
--
--   **Formalization Note.** Agents $1,2$ are `0, 1 : Fin 2`, so $\rho_1=$ `ρ 0` and $\rho_2=$ `ρ 1`. Minima and maxima over finite nonempty sets of reals are written `sInf` and `sSup`. The value $1$ is included in each maximum, as in `formulaV`, `formulaC` and `formulaD`, so the maximum is defined even when no pair $a\prec b$ exists.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Theorem 1, p. 22 (PDF 23): the displays for R*_v, R*_c, R*_d, the monotonicity remark, and the recurrence DP(C_j') = min{rho_2(C_j'), min DP(C_j)}

import Mathlib
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

theorem theorem_1_dp {k : ℕ} (σ : SignalOrders 2 k) :
    (∀ (g : Profile 2 k → ℝ) (b : Profile 2 k),
      sInf (g '' {a | a = b ∨ Prec σ a b}) =
        sInf ({g b} ∪ {d | ∃ a, arc σ a b ∧ a ≠ b ∧
          d = sInf (g '' {c | c = a ∨ Prec σ c a})})) ∧
    (∀ ρ : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < ρ i s) →
      formulaD ρ σ = sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = min (1 / sInf (ρ 1 '' {a | Prec σ a b})) (1 / ρ 0 b)})) ∧
    (∀ ρ : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) →
      formulaV ρ σ = sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = 1 / conflictF (sInf (ρ 1 '' {a | Prec σ a b})) (ρ 0 b)})) ∧
    (∀ ρ : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) →
      formulaC ρ σ = sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = conflictF (1 / sInf (ρ 1 '' {a | Prec σ a b})) (1 / ρ 0 b)})) := by sorry

end InterdepComplexity
