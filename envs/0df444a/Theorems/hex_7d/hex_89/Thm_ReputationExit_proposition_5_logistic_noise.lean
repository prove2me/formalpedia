-- Prove2me | Theorems.hex_7d.hex_89.Thm_ReputationExit_proposition_5_logistic_noise
-- name    : ReputationExit.proposition_5_logistic_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:20:52.786216+00:00
-- url     : https://prove2.me/theorems/7d890db5-6a92-57e2-9759-1723fe9220cc
-- title:
--   Proposition 5 for logistic noise and any $C^1$ prior with bounded derivative (no Assumption 3 needed)
-- statement:
--   Proposition 5 of the paper holds unconditionally for logistic noise and any smooth enough prior: Assumption 3 never has to be checked separately (Luo, *Reputation in the Shadow of Exit*, Proposition 5, pp. 20-21, in the corrected form with costs in a compact interval; Assumption 3, p. 20).
--
--   **Setting.** In the regime-change game of Section 5, the regime's strength $\theta$ has prior density $p$, and each dissident observes $x=\theta+\varsigma e$ with noise density
--   $$
--   q(e)=\frac{1}{4\cosh^2(e/2)}=\frac{e^{-e}}{(1+e^{-e})^2},
--   $$
--   the standard logistic density. A dissident attacks or not. An attack succeeds when the mass of attackers $A(\theta)$ exceeds $\theta$, and a failed attack costs $c>0$. Let $s_{x^*}(x)=\mathbf 1\{x<x^*\}$ denote the cutoff strategy.
--
--   **Statement.** Let $p:\mathbb R\to\mathbb R$ satisfy:
--
--   1. $p$ is continuously differentiable with $|p'|\le M$;
--   2. $p>0$, $p$ is bounded, integrable, and $\int p=1$;
--   3. $p(\mu+x)=p(\mu-x)$ for all $x$, with $\mu\in(0,1)$.
--
--   Let $0<c_{lo}\le c_{hi}$. Then there is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ there are functions $x^*,\theta^*$ with the following properties:
--
--   - for every $c\in[c_{lo},c_{hi}]$, the cutoff strategy $s_{x^*(c)}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy agrees with it almost everywhere with respect to the signal distribution;
--   - $\theta^*$ is strictly decreasing on $[c_{lo},c_{hi}]$;
--   - for every $c\in[c_{lo},c_{hi}]$, the attack against $s_{x^*(c)}$ succeeds at strength $\theta$, i.e. $\theta\le A(\theta)$, if and only if $\theta\le\theta^*(c)$.
--
--   The punishment cost function $\kappa$ and the bound $\bar c$ play no role. Assumption 3 at every noise level follows from conditions 1-3 alone, because the logistic density is log-concave. This gives a family of information structures beyond the normal-normal case of footnote 21 in which the global-games selection of Proposition 5 is fully verified.
--
--   **Formalization Note.** The game is the structure `⟨cmax, hcmax, kappa, mu, p, q⟩` with $q$ the logistic density written as `1 / (4 * Real.cosh (e / 2) ^ 2)`. `SurvivesIDSDS ς c π` is survival of iterated deletion of strictly dominated strategies, `signalLaw ς` is the marginal law of a signal, and `attackMass ς π θ` is $A(\theta)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5, pp. 20-21 (corrected form with compact cost interval); Assumption 3, p. 20; footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20-21 (corrected form proposition_5_v2: costs in a compact [clo, chi] ⊂ (0,∞)), for logistic noise q(e) = 1/(4 cosh²(e/2)) and a C¹ prior density with bounded derivative, strictly positive, bounded, integrable with integral 1 and symmetric about mu ∈ (0,1): for all small ς the cutoff strategy is the essentially unique survivor of iterated deletion of strictly dominated strategies and the success threshold θ* is strictly decreasing in c. No Assumption 3 hypothesis is needed: it holds automatically (Assumption 3, p. 20). -/
theorem proposition_5_logistic_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ)
    (hp : ContDiff ℝ 1 p) (M : ℝ) (hM : ∀ x, |deriv p x| ≤ M) (hpos : ∀ θ, 0 < p θ)
    (hbdd : BddAbove (Set.range p)) (hint : Integrable p) (hone : ∫ θ, p θ = 1)
    (hsymm : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
