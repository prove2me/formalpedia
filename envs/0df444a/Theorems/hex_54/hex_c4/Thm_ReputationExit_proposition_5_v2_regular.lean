-- Prove2me | Theorems.hex_54.hex_c4.Thm_ReputationExit_proposition_5_v2_regular
-- name    : ReputationExit.proposition_5_v2_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:22.622202+00:00
-- url     : https://prove2.me/theorems/54c4f95c-dd44-508f-a00b-c885ddea85cf
-- title:
--   Proposition 5 (essentially unique cutoff play) for a regular prior
-- statement:
--   This is Proposition 5 of Luo, *Reputation in the Shadow of Exit* (pp. 20-21; proof pp. 35-36), in the corrected form of the milestone `ReputationExit.proposition_5_v2`, under an extra regularity assumption on the prior density $p$ of the regime strength $\theta$. The source states: "Suppose $\varsigma<\tilde\varsigma$ for some $\tilde\varsigma>0$ sufficiently small. Then for all $c$, there exists functions $x^*,\theta^*$ such that (1) the strategy $s(x,c)=\mathbf 1\{x<x^*(c)\}$ is the (essentially) unique strategy surviving iterative deletion of strictly dominated strategies; (2) $\theta^*(c)$ is strictly decreasing in $c$, and $\int s(x,c)\,dF_{x\mid\theta}\ge\theta$ if and only if $\theta\le\theta^*(c)$."
--
--   **Setting.** Consider the regime-change game of Section 5 with prior density $p$, noise density $q$ and signals $x=\theta+\varsigma\varepsilon$. Fix a compact range of costs $[\underline c,\bar c]\subset(0,\infty)$. Assume in addition that
--
--   1. $p$ is Lipschitz, and
--   2. $\log p$ is strictly differentiable at every $\theta\in(0,1)$; for instance, $p$ is $C^1$ with bounded derivative.
--
--   **Statement.** There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds there are functions $x^*,\theta^*$ with:
--
--   1. for every $c\in[\underline c,\bar c]$, the cutoff strategy $\mathbf 1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy equals it almost everywhere under the law of a signal;
--   2. $\theta^*$ is strictly decreasing on $[\underline c,\bar c]$; and
--   3. for every $c\in[\underline c,\bar c]$ and every $\theta$,
--   $$\int \mathbf 1\{x<x^*(c)\}\,dF_{x\mid\theta}\ \ge\ \theta\quad\Longleftrightarrow\quad\theta\le\theta^*(c).$$
--
--   The milestone statement is the same with the two regularity hypotheses removed. Assumption 3 alone gives continuity and differentiability of the posterior density, but no control of the variation of $\log p$ at the scale of the noise. That control is what the standard global-games uniqueness argument (the unique zero of $\Phi(c,\cdot)$) uses. The theorem confirms Proposition 5 for all regular priors, such as normal priors.
--
--   **Formalization Note** Everything except `hLip` and `hdiff` is copied verbatim from `ReputationExit.proposition_5_v2`, so the two statements differ exactly by these hypotheses.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5, Proposition 5, pp. 20-21; proof in Appendix A, pp. 35-36

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20--21 (proof pp. 35--36), in the corrected form `proposition_5_v2` (costs in a compact interval of (0,∞)), for a prior density that is Lipschitz with `log p` strictly differentiable on (0,1). -/
theorem proposition_5_v2_regular (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
