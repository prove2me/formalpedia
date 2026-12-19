-- Prove2me | Theorems.hex_82.hex_7d.Thm_ReputationExit_nash_single_valued_regular
-- name    : ReputationExit.nash_single_valued_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:15:06.304484+00:00
-- url     : https://prove2.me/theorems/827da907-23be-57c1-b0e9-d97125f949a3
-- title:
--   Proposition 5 implies $N(c)$ is single-valued (regular prior)
-- statement:
--   This formalizes the first consequence of Proposition 5 drawn in Luo, *Reputation in the Shadow of Exit* (p. 21): "Proposition 5 implies not only that $N(c)$ is single-valued, but that both the set of states which successfully guard against attacks and the cutoff state are themselves monotone." Single-valuedness of $N(c)$ is what lets the regime-change game satisfy the hypotheses of the general model, e.g. the connectedness of $N(c^*)$ used in Theorem 1.
--
--   **Setting.** Consider the regime-change game of Section 5. Assume, as in [Proposition 5 for a regular prior](p2m:theorem/54c4f95c-dd44-508f-a00b-c885ddea85cf), that the prior density $p$ is Lipschitz and $\log p$ is strictly differentiable on $(0,1)$. Fix costs $0<\underline c\le\bar c$. For a commitment action $c$, $N(c)$ is the set of attack profiles $\pi$ (fractions of dissidents attacking at each signal) that are Nash equilibria of the dissidents' game when the regime plays $c$.
--
--   **Statement.** There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds, every action set $C$ and every $c\in C$ with $c\in[\underline c,\bar c]$, there is a cutoff $x^*$ such that every $\pi\in N(c)$ produces the same outcome as the cutoff strategy $\mathbf 1\{x<x^*\}$:
--
--   1. the aggregate attack coincides at every state: $A_\pi(\theta)=A_{x^*}(\theta)$ for all $\theta$;
--   2. the survival probability coincides: $P_\theta\big(A_\pi(\theta)\le\theta\big)=P_\theta\big(A_{x^*}(\theta)\le\theta\big)$.
--
--   In particular, $N(c)$ is single-valued in every payoff-relevant respect: the exit probability $f$ and the regime's payoff $f\,(1-\kappa(c))$ are the same for all $\pi\in N(c)$.
--
--   **Formalization Note** Attack profiles are functions of the signal. Two profiles that agree almost everywhere under the signal law are distinct functions but induce the same aggregate attack, so single-valuedness is stated through the aggregate attack and the survival probability.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, paragraph after Proposition 5, p. 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, p. 21: "Proposition 5 implies ... that N(c) is single-valued", for a regular prior and costs in a compact interval. -/
theorem nash_single_valued_regular (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ {C : Set ℝ} (c : C), (c : ℝ) ∈ Set.Icc clo chi →
        ∃ xs : ℝ, ∀ π ∈ G.nash ς (PMF.pure c),
          (∀ θ, G.attackMass ς π.1 θ = G.attackMass ς (RegimeGame.cutoff xs).1 θ) ∧
          G.survivalProb ς π.1 = G.survivalProb ς (RegimeGame.cutoff xs).1 := by sorry

end ReputationExit
