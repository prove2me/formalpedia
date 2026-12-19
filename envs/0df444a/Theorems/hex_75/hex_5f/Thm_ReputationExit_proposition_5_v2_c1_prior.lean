-- Prove2me | Theorems.hex_75.hex_5f.Thm_ReputationExit_proposition_5_v2_c1_prior
-- name    : ReputationExit.proposition_5_v2_c1_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:11:41.272843+00:00
-- url     : https://prove2.me/theorems/755fc07c-99b4-5929-863f-384f7de794a0
-- title:
--   Proposition 5 (essentially unique cutoff play) for $C^1$ priors with bounded derivative
-- statement:
--   This is Proposition 5 of Luo, *Reputation in the Shadow of Exit* (pp. 20-21; proof pp. 35-36), in the corrected form of the milestone `ReputationExit.proposition_5_v2`, for priors with a continuously differentiable density of bounded derivative. The source: "Suppose $\varsigma<\tilde\varsigma$ for some $\tilde\varsigma>0$ sufficiently small. Then for all $c$, there exists functions $x^*,\theta^*$ such that (1) the strategy $s(x,c)=\mathbf 1\{x<x^*(c)\}$ is the (essentially) unique strategy surviving iterative deletion of strictly dominated strategies; (2) $\theta^*(c)$ is strictly decreasing in $c$, and $\int s(x,c)\,dF_{x\mid\theta}\ge\theta$ if and only if $\theta\le\theta^*(c)$."
--
--   **Statement.** Consider the regime-change game of Section 5 whose prior density of the regime strength $\theta$ is $p\in C^1(\mathbb R)$ with $|p'|\le M$. Fix costs $0<\underline c\le\bar c$. There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds there are functions $x^*,\theta^*$ with:
--
--   1. for every $c\in[\underline c,\bar c]$, the cutoff strategy $\mathbf 1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy equals it almost everywhere under the law of a signal;
--   2. $\theta^*$ is strictly decreasing on $[\underline c,\bar c]$;
--   3. for every $c\in[\underline c,\bar c]$ and every $\theta$: $\int\mathbf 1\{x<x^*(c)\}\,dF_{x\mid\theta}\ge\theta$ if and only if $\theta\le\theta^*(c)$.
--
--   This covers the smooth priors of the global-games literature. Assumption 3 alone makes the posterior density differentiable but bounds neither $(\log p)'$ nor its oscillation at the noise scale, which is why the milestone itself remains open.
--
--   **Formalization Note** The conclusion is copied verbatim from `ReputationExit.proposition_5_v2`; only the hypothesis on the prior is added.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5, Proposition 5, pp. 20-21; proof in Appendix A, pp. 35-36

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20--21, corrected form `proposition_5_v2`, for a C¹ prior density with bounded derivative. -/
theorem proposition_5_v2_c1_prior (G : RegimeGame) (hp : ContDiff ℝ 1 G.p) (M : ℝ) (hM : ∀ x, |deriv G.p x| ≤ M)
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
