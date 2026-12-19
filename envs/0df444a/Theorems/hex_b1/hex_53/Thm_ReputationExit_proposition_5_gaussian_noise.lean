-- Prove2me | Theorems.hex_b1.hex_53.Thm_ReputationExit_proposition_5_gaussian_noise
-- name    : ReputationExit.proposition_5_gaussian_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:33:14.649913+00:00
-- url     : https://prove2.me/theorems/b153b3cc-c774-5ea5-b935-ea33bec19c62
-- title:
--   Proposition 5 for normal noise and any $C^1$ symmetric prior with bounded derivative (no Assumption 3 needed)
-- statement:
--   With normal noise, Proposition 5 of the paper holds for every smooth symmetric prior, and Assumption 3 never has to be checked (Luo, *Reputation in the Shadow of Exit*, Proposition 5, pp. 20-21, in the corrected form with costs in a compact interval; Assumption 3 and footnote 21, p. 20).
--
--   **Setting.** In the regime-change game of Section 5, the regime's strength $\theta$ has prior density $p$, and each dissident observes $x=\theta+\varsigma e$ with standard normal noise
--   $$
--   q(e)=\frac{1}{\sqrt{2\pi}}\,e^{-e^2/2}.
--   $$
--   A dissident attacks or not. An attack succeeds when the mass of attackers $A(\theta)$ exceeds $\theta$, and a failed attack costs $c>0$. Let $s_{x^*}(x)=\mathbf 1\{x<x^*\}$ denote the cutoff strategy.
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
--   Footnote 21 points to the normal-normal case. This result keeps the normal noise but allows any prior satisfying 1-3, for example mixtures of normals with a common mean or other smooth symmetric unimodal densities. The punishment cost function $\kappa$ and the bound $\bar c$ play no role.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, p, q⟩` with $q$ written as `Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)`. `SurvivesIDSDS ς c π` is survival of iterated deletion of strictly dominated strategies, `signalLaw ς` is the marginal law of a signal, and `attackMass ς π θ` is $A(\theta)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5, pp. 20-21 (corrected form with compact cost interval); Assumption 3 and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20-21 (corrected form proposition_5_v2: costs in a compact [clo, chi] ⊂ (0,∞)), for standard normal noise q(e) = exp(-e²/2)/√(2π) and a C¹ prior density with bounded derivative, strictly positive, bounded, integrable with integral 1 and symmetric about mu ∈ (0,1): for all small ς the cutoff strategy is the essentially unique survivor of iterated deletion of strictly dominated strategies and the success threshold θ* is strictly decreasing in c. Assumption 3 (p. 20) holds automatically. -/
theorem proposition_5_gaussian_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ)
    (hp : ContDiff ℝ 1 p) (M : ℝ) (hM : ∀ x, |deriv p x| ≤ M) (hpos : ∀ θ, 0 < p θ)
    (hbdd : BddAbove (Set.range p)) (hint : Integrable p) (hone : ∫ θ, p θ = 1)
    (hsymm : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
