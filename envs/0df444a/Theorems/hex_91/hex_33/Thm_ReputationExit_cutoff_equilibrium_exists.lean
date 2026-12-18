-- Prove2me | Theorems.hex_91.hex_33.Thm_ReputationExit_cutoff_equilibrium_exists
-- name    : ReputationExit.cutoff_equilibrium_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:06.97021+00:00
-- url     : https://prove2.me/theorems/91336634-2bba-5879-8bf5-6f8795418cb2
-- title:
--   A cutoff equilibrium exists: $\Phi(c,x^*)=0$ and $\mathbf 1\{x<x^*\}\in N(c)$
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3. Let the regime play a pure punishment $c>0$ from its action set $C$. Suppose there are dominance regions in the signal space: $F_\theta(0\mid x)>\frac{c}{1+c}$ for all $x<\ell_0$ and $F_\theta(1\mid x)<\frac{c}{1+c}$ for all $x\ge u_0$, where $F_\theta(\cdot\mid x)$ is the posterior CDF of the strength. Then there is a cutoff $x^*$ such that
--
--   1. the marginal dissident is indifferent, $\Phi(c,x^*)=U\bigl(c,\mathbf 1\{\cdot<x^*\},x^*\bigr)=0$;
--   2. the cutoff profile $s(x)=\mathbf 1\{x<x^*\}$ is a Nash equilibrium of the dissidents' game at $c$, i.e. $s\in N(c)$.
--
--   In particular $N(c)\neq\emptyset$. This is the existence half of Proposition 5 and the indifference condition $U_i(c,x^*(c),x^*(c))=0$ of its proof (p. 35 of the source). Theorem 2(1) uses it for the commitment action $c^*$, where the short-run best-response set $N(c^*)$ must be nonempty. By the platform theorem `signal_dominance_small_noise`, the dominance hypotheses hold for all small $\varsigma$ uniformly over $c$ in any compact subinterval of $(0,\infty)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5, pp. 20-21, and its proof, p. 35 ("In equilibrium, it must be that U_i(c,x*(c),x*(c)) = 0")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem cutoff_equilibrium_exists (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {C : Set ℝ} (c : C) (hc : 0 < (c : ℝ)) (ℓ0 u0 : ℝ)
    (hdomL : ∀ x < ℓ0, (c : ℝ) / (1 + c) < G.condCdfTheta ς x 0)
    (hdomU : ∀ x, u0 ≤ x → G.condCdfTheta ς x 1 < (c : ℝ) / (1 + c)) :
    ∃ xs : ℝ, G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 ∧
      RegimeGame.cutoff xs ∈ G.nash ς (PMF.pure c) := by sorry
