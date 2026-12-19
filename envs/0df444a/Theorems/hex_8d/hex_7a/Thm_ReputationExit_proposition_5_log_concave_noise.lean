-- Prove2me | Theorems.hex_8d.hex_7a.Thm_ReputationExit_proposition_5_log_concave_noise
-- name    : ReputationExit.proposition_5_log_concave_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:40:33.966467+00:00
-- url     : https://prove2.me/theorems/8d7a0c0f-c90f-52ba-8274-b5abebf4841b
-- title:
--   Proposition 5 for any log-concave $C^1$ noise and $C^1$ symmetric prior (no Assumption 3 needed)
-- statement:
--   Proposition 5 of the paper holds for every log-concave noise and every smooth symmetric prior, and Assumption 3 never has to be checked (Luo, *Reputation in the Shadow of Exit*, Proposition 5, pp. 20-21, in the corrected form with costs in a compact interval; Assumption 3 and footnote 21, p. 20).
--
--   **Setting.** In the regime-change game of Section 5, the regime's strength $\theta$ has prior density $p$, and each dissident observes $x=\theta+\varsigma e$ where $e$ has density $q$. An attack succeeds when the mass of attackers $A(\theta)$ exceeds $\theta$, and a failed attack costs $c>0$. Let $s_{x^*}(x)=\mathbf 1\{x<x^*\}$ denote the cutoff strategy.
--
--   **Hypotheses on the noise.** The noise density $q$ is continuous with $0<q\le Q$, integrable with $\int q=1$, symmetric, differentiable with continuous derivative $|q'|\le Q'$, and log-concave in the likelihood-ratio form
--   $$
--   q(u_2+d)\,q(u_1)\le q(u_1+d)\,q(u_2)\qquad(u_1\le u_2,\ d\ge0).
--   $$
--   Examples are the normal and logistic densities.
--
--   **Hypotheses on the prior.** $p$ is continuously differentiable with $|p'|\le M$, strictly positive, bounded, integrable with $\int p=1$, and $p(\mu+x)=p(\mu-x)$ for all $x$, where $\mu\in(0,1)$.
--
--   **Statement.** Let $0<c_{lo}\le c_{hi}$. There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ there are functions $x^*,\theta^*$ with the following properties:
--
--   - for every $c\in[c_{lo},c_{hi}]$, the cutoff strategy $s_{x^*(c)}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy agrees with it almost everywhere with respect to the signal distribution;
--   - $\theta^*$ is strictly decreasing on $[c_{lo},c_{hi}]$;
--   - for every $c\in[c_{lo},c_{hi}]$, the attack against $s_{x^*(c)}$ succeeds at strength $\theta$, i.e. $\theta\le A(\theta)$, iff $\theta\le\theta^*(c)$.
--
--   This subsumes the normal-normal case of footnote 21 and the normal-noise and logistic-noise versions.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, p, q⟩`. `SurvivesIDSDS`, `signalLaw` and `attackMass` are iterated-deletion survival, the marginal law of a signal, and $A(\theta)$. The punishment cost parameters play no role.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5, pp. 20-21 (corrected form with compact cost interval); Assumption 3 and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20-21 (corrected form proposition_5_v2: costs in a compact [clo, chi] ⊂ (0,∞)), for any continuous, bounded, symmetric, log-concave C¹ noise density q with bounded derivative and any C¹ prior density with bounded derivative, strictly positive, bounded, integrable with integral 1 and symmetric about mu ∈ (0,1): for small ς the cutoff strategy is the essentially unique survivor of iterated deletion of strictly dominated strategies and θ* is strictly decreasing. Assumption 3 (p. 20) holds automatically. -/
theorem proposition_5_log_concave_noise (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ)
    (hp : ContDiff ℝ 1 p) (M : ℝ) (hM : ∀ x, |deriv p x| ≤ M) (hpos : ∀ θ, 0 < p θ)
    (hbdd : BddAbove (Set.range p)) (hint : Integrable p) (hone : ∫ θ, p θ = 1)
    (hsymm : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, q⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
