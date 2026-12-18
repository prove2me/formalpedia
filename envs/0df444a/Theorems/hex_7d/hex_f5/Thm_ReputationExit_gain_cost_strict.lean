-- Prove2me | Theorems.hex_7d.hex_f5.Thm_ReputationExit_gain_cost_strict
-- name    : ReputationExit.gain_cost_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:37:42.078801+00:00
-- url     : https://prove2.me/theorems/7df50b4e-bf66-5064-b82a-de1ae110f971
-- title:
--   Higher cost of failed attack strictly lowers the gain from attacking
-- statement:
--   In the dissidents' game of the regime-change model, let $U(c,x,y)$ be the interim gain from attacking rather than not for a dissident with signal $x$. Here the cost of a failed attack is $c$ and all other dissidents use the cutoff strategy $\mathbf 1\{x'<y\}$:
--   $$U(c,x,y)=\mathbb E\big[(1+c)\mathbf 1\{\theta<A_y(\theta)\}-c\ \big|\ x\big]=(1+c)\,P\big(\theta<A_y(\theta)\mid x\big)-c .$$
--
--   **Claim.** Under Assumption 3 at noise level $\varsigma>0$, for all $x,y$ and all costs $c<c'$,
--   $$U(c',x,y)<U(c,x,y).$$
--
--   The gain is affine in the cost with slope $P(\theta<A_y(\theta)\mid x)-1$. This slope is strictly negative because the posterior density is positive and the regime always survives when $\theta\ge1$. The inequality drives the comparative statics of Proposition 5: a higher cost lowers the equilibrium cutoff.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 5, p. 35: U_i(c',x,y) − U_i(c,x,y) = (c'−c)[F_θ(θ*(y)|x) − 1] < 0

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

namespace ReputationExit

open MeasureTheory Set

theorem gain_cost_strict (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) (y x : ℝ)
    {c c' : ℝ} (hcc : c < c') :
    G.gain ς c' (RegimeGame.cutoff y).1 x < G.gain ς c (RegimeGame.cutoff y).1 x := by sorry

end ReputationExit
