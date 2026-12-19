-- Prove2me | Theorems.hex_99.hex_23.Thm_ReputationExit_regime_patience_effect
-- name    : ReputationExit.regime_patience_effect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:44:33.243975+00:00
-- url     : https://prove2.me/theorems/99231544-a782-5165-8b58-bcead88a9cc9
-- title:
--   Regime patience effect: lower Stackelberg punishments increase in $\delta$ (strong set order)
-- statement:
--   This is the patience effect for the repeated regime-change game of Luo, *Reputation in the Shadow of Exit*: a regime seeking to fend off a coordinated attack invests more in survival when it is more patient (Appendix B.2, p. 41; see also p. 6).
--
--   **Setting.** Let $p$ be the prior density of the regime strength $\theta$ and $q$ the noise density, and let $\kappa$ be the cost of punishment. Assume:
--
--   1. $p$ is Lipschitz, $\log p$ is strictly differentiable on $(0,1)$, and $\theta$ has finite variance;
--   2. the regime chooses a punishment from $C=\{0\}\cup[c_{lo},c_{hi}]$ with $0<c_{lo}\le c_{hi}$;
--   3. $\kappa(c)\le 1$ for every $c\in C$, so that the stage payoff $f(\pi,c)\,(1-\kappa(c))$ is nonnegative.
--
--   For noise $\varsigma$, let $c^*_\delta(\varsigma)\subseteq C$ be the set of lower Stackelberg actions of the regime with discount factor $\delta$, i.e. the maximizers over $c\in C$ of
--
--   $$
--   \min_{\pi\in N(c)}\ \frac{f(\pi,c)\,\big(1-\kappa(c)\big)}{1-\delta f(\pi,c)},
--   $$
--
--   where $N(c)$ is the dissidents' Nash correspondence and $f(\pi,c)=P_\theta(A_\pi(\theta)\le\theta)$ is the survival probability.
--
--   **Statement.** There is $\bar\varsigma>0$ such that for every $\varsigma\in(0,\bar\varsigma)$ at which Assumption 3 holds, and all $0<\delta_1\le\delta_2<1$,
--
--   $$
--   c^*_{\delta_1}(\varsigma)\ \le_{\mathrm{sso}}\ c^*_{\delta_2}(\varsigma),
--   $$
--
--   that is, for $c\in c^*_{\delta_1}(\varsigma)$ and $c'\in c^*_{\delta_2}(\varsigma)$ one has $\min(c,c')\in c^*_{\delta_1}(\varsigma)$ and $\max(c,c')\in c^*_{\delta_2}(\varsigma)$.
--
--   This is Proposition B.1 (the patience effect) specialized to the regime game. The cost of punishment may rise arbitrarily fast in $c$, and a more patient regime still never chooses a strictly milder punishment. This is the comparative static behind the paper's observation that more patient regimes are more likely to be cruel, even when this harms the regime.
--
--   **Formalization Note.** The punishment set $\{0\}\cup[c_{lo},c_{hi}]$ is the cost range on which the corrected Proposition 5 gives a unique equilibrium survival probability for small noise. Stackelberg actions are taken in the regime's reputation environment `G.toEnv ς C`, and the strong set order is `StrongSetLE`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.2, p. 41 (paragraph after Proposition B.1, "a regime seeking to fend off a coordinated attack will invest more in survival when they are more patient"); p. 6; Proposition 5 (pp. 20-21)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Appendix B.2, p. 41 (after Proposition B.1): "a regime seeking to fend off a coordinated attack will invest more in survival when they are more patient" (also p. 6). Formalized for the regime game with punishments in `{0} ∪ [clo, chi]` (the cost range of Proposition 5, corrected form), a Lipschitz prior density with `log p` strictly differentiable on (0,1), finite prior variance and `κ ≤ 1` on the action set: for all small noise levels at which Assumption 3 holds, the set of lower Stackelberg actions is increasing in the discount factor in the strong set order. -/
theorem regime_patience_effect (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        StrongSetLE ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁)
          ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) := by sorry

end ReputationExit
