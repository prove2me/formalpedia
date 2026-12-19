-- Prove2me | Theorems.hex_7e.hex_3f.Thm_ReputationExit_regime_patience_extremal_actions_exist
-- name    : ReputationExit.regime_patience_extremal_actions_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:54:28.83189+00:00
-- url     : https://prove2.me/theorems/7e3f7dbb-fdc4-5f61-9798-08cd38e97f67
-- title:
--   Regime game: the largest and smallest Stackelberg punishments exist and are nondecreasing in $\delta$
-- statement:
--   The harshest and the mildest optimal punishments of a regime exist and rise with patience (Luo, *Reputation in the Shadow of Exit*, Appendix B.2, p. 41).
--
--   **Setting.** Assume the following:
--
--   1. the prior density $p$ is Lipschitz, $\log p$ is strictly differentiable on $(0,1)$, and $\theta$ has finite variance;
--   2. punishments lie in $C=\{0\}\cup[c_{lo},c_{hi}]$ with $0<c_{lo}\le c_{hi}$;
--   3. the cost satisfies $\kappa\le1$ on $C$ and is continuous on $[c_{lo},c_{hi}]$.
--
--   For noise $\varsigma$ and discount factor $\delta$, let $c^*_\delta(\varsigma)\subseteq C$ be the set of lower Stackelberg actions, i.e. the maximizers over $c\in C$ of $\min_{\pi\in N(c)} f(\pi,c)(1-\kappa(c))/(1-\delta f(\pi,c))$.
--
--   **Statement.** There is $\bar\varsigma>0$ such that for every $\varsigma\in(0,\bar\varsigma)$ at which Assumption 3 holds:
--
--   1. for every $\delta\in(0,1)$, the set $c^*_\delta(\varsigma)$ has a largest element $\sup c^*_\delta(\varsigma)$ and a smallest element $\inf c^*_\delta(\varsigma)$;
--   2. for $0<\delta_1\le\delta_2<1$,
--
--   $$
--   \sup c^*_{\delta_1}(\varsigma)\le\sup c^*_{\delta_2}(\varsigma),\qquad \inf c^*_{\delta_1}(\varsigma)\le\inf c^*_{\delta_2}(\varsigma).
--   $$
--
--   The source calls Proposition B.1 a weak comparative static because it orders sets of optimal actions rather than single actions. In the regime game, the two extremal selections exist and are nondecreasing in patience. A more patient regime therefore chooses a harshest optimal punishment at least as harsh, and a mildest optimal punishment at least as harsh.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.2, p. 41 (paragraph after Proposition B.1); Proposition 5 (pp. 20-21)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Appendix B.2, p. 41 (Proposition B.1 as "a weak comparative static", applied to the regime game). Under the hypotheses of `regime_patience_effect`, with κ also continuous on [clo, chi]: for all small noise levels at which Assumption 3 holds, every set of lower Stackelberg punishments has a largest and a smallest element, and both are nondecreasing in the discount factor. -/
theorem regime_patience_extremal_actions_exist (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1)
    (hκc : ContinuousOn G.kappa (Set.Icc clo chi)) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)) ∧
        IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ))) ∧
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) := by sorry

end ReputationExit
