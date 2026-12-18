-- Prove2me | Theorems.hex_cd.hex_08.Thm_ReputationExit_proposition_5_cutoff
-- name    : ReputationExit.proposition_5_cutoff
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:32:42.902989+00:00
-- url     : https://prove2.me/theorems/cd082eca-19d6-5d64-9c78-9db7c844e0f1
-- title:
--   Proposition 5(1): essentially unique cutoff play, with the cutoff decreasing in the cost
-- statement:
--   Consider the dissidents' stage game of the regime-change model (Section 5). The strength $\theta$ has a density $p$, each dissident observes $x_i=\theta+\varsigma\varepsilon_i$, and attacking pays $1$ if the regime falls and $-c$ otherwise.
--
--   **Claim.** There is $\tilde\varsigma>0$ with the following property. For every noise level $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds, there is a cutoff function $x^*:(0,\infty)\to\mathbb R$ such that:
--
--   1. for every cost $c>0$, the cutoff strategy $s(x)=\mathbf 1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies;
--   2. every strategy that survives the deletion agrees with $s$ almost everywhere with respect to the law of a dissident's signal;
--   3. $x^*$ is strictly decreasing on $(0,\infty)$.
--
--   Parts 1 and 2 are Proposition 5(1). Part 3 is the step of the proof showing that a higher cost of failed attacks lowers the equilibrium cutoff. Together with the [threshold lemma](p2m:theorem/bb1614ca-4197-5092-bb85-f1e2103d932b) it yields Proposition 5(2).
--
--   **Formalization Note** IDSDS is formalized over measurable attack profiles $\pi:\mathbb R\to[0,1]$. A strategy is deleted at a signal where the action it takes is strictly worse against every surviving profile.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5(1), pp. 20-21, and its proof, Appendix pp. 35-36 (unique cutoff via Frankel-Morris-Pauzner 2003, Theorem 1; x*(c') < x*(c) for c' > c)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

namespace ReputationExit

open MeasureTheory Set

theorem proposition_5_cutoff (G : RegimeGame) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn xstar (Set.Ioi 0) := by sorry

end ReputationExit
