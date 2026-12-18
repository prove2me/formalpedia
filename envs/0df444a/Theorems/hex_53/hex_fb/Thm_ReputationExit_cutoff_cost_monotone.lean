-- Prove2me | Theorems.hex_53.hex_fb.Thm_ReputationExit_cutoff_cost_monotone
-- name    : ReputationExit.cutoff_cost_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:12:07.09955+00:00
-- url     : https://prove2.me/theorems/53fbf03d-b54c-57fb-b609-d851f7a48b24
-- title:
--   Equilibrium cutoff and critical state decrease in the cost
-- statement:
--   This is the comparative-statics step in the proof of Proposition 5 (Appendix, pp. 35–36): a higher cost of a failed attack moves the equilibrium cutoff, and the critical state, strictly down.
--
--   Fix a noise level $\varsigma > 0$ at which Assumption 3 holds, and two costs $c < c'$. Write
--   $$\Phi(c,y) = \operatorname{gain}_\varsigma\big(c, \text{cutoff}(y), y\big)$$
--   for the interim gain from attacking at signal $y$ when everyone attacks exactly below $y$. Suppose:
--
--   1. $x$ is an equilibrium cutoff at cost $c$, that is, $\Phi(c,x) = 0$;
--   2. $\Phi(c',\cdot)$ crosses zero once, at $x'$: $\Phi(c',y) > 0$ for $y < x'$ and $\Phi(c',y) < 0$ for $y > x'$.
--
--   Then
--   $$x' < x \qquad\text{and}\qquad \hat\theta(x') < \hat\theta(x),$$
--   where $\hat\theta(k)$ is the critical state of the cutoff profile $k$. It is characterized by $\theta \le A_\varsigma(\text{cutoff }k)(\theta) \iff \theta \le \hat\theta(k)$, with $A_\varsigma$ the attack mass.
--
--   In words: raising the cost of failed revolutions lowers the signal threshold below which dissidents attack. It also shrinks the set of states in which the regime falls.
--
--   **Formalization Note** The critical-state map is quantified universally through its defining property. Such a map exists and is unique.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Proposition 5, pp. 35-36 ("Phi(c,x*(c)) ... Hence x*(c') < x*(c)")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem cutoff_cost_monotone (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c c' : ℝ} (hcc : c < c') {x x' : ℝ}
    (hx : G.gain ς c (RegimeGame.cutoff x).1 x = 0)
    (hx'1 : ∀ y < x', 0 < G.gain ς c' (RegimeGame.cutoff y).1 y)
    (hx'2 : ∀ y, x' < y → G.gain ς c' (RegimeGame.cutoff y).1 y < 0) :
    x' < x ∧ ∀ θh : ℝ → ℝ,
      (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) → θh x' < θh x := by sorry
