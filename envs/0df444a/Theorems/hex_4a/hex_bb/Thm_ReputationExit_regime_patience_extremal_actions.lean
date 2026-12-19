-- Prove2me | Theorems.hex_4a.hex_bb.Thm_ReputationExit_regime_patience_extremal_actions
-- name    : ReputationExit.regime_patience_extremal_actions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:48:01.720067+00:00
-- url     : https://prove2.me/theorems/4abbb7e7-0a6e-51c4-9f06-0e184aec6053
-- title:
--   Regime game: the largest and smallest Stackelberg punishments are nondecreasing in $\delta$
-- statement:
--   The extremal Stackelberg punishments of a regime rise with patience (Luo, *Reputation in the Shadow of Exit*, Appendix B.2, p. 41).
--
--   **Setting.** The setting is that of the regime patience effect. The prior density $p$ is Lipschitz, $\log p$ is strictly differentiable on $(0,1)$, and $\theta$ has finite variance. Punishments lie in $C=\{0\}\cup[c_{lo},c_{hi}]$ with $0<c_{lo}\le c_{hi}$, and $\kappa\le1$ on $C$. Let $c^*_\delta(\varsigma)\subseteq C$ be the set of lower Stackelberg actions of the regime at noise $\varsigma$ and discount factor $\delta$.
--
--   **Statement.** There is $\bar\varsigma>0$ such that the following holds for every $\varsigma\in(0,\bar\varsigma)$ at which Assumption 3 holds, and all $0<\delta_1\le\delta_2<1$:
--
--   1. if $c_1=\max c^*_{\delta_1}(\varsigma)$ and $c_2=\max c^*_{\delta_2}(\varsigma)$, then $c_1\le c_2$;
--   2. if $c_1=\min c^*_{\delta_1}(\varsigma)$ and $c_2=\min c^*_{\delta_2}(\varsigma)$, then $c_1\le c_2$.
--
--   The source notes that Proposition B.1 is a weak comparative static: it orders the sets $c^*_\delta$ in the strong set order rather than a single optimal action. This result makes the resulting monotone selections explicit. The harshest and the mildest optimal punishments are both nondecreasing in patience. In particular, when $c^*_\delta(\varsigma)$ is a singleton for every $\delta$, the optimal punishment is nondecreasing in $\delta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.2, p. 41 (paragraph after Proposition B.1: "a weak comparative static"; "a regime seeking to fend off a coordinated attack will invest more in survival when they are more patient")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Appendix B.2, p. 41: Proposition B.1 is "a weak comparative static" for the regime game. Under the hypotheses of `regime_patience_effect` (punishments in `{0} ∪ [clo, chi]`), the largest and the smallest lower Stackelberg punishments, when they exist, are nondecreasing in the discount factor. -/
theorem regime_patience_extremal_actions (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ → ∀ c₁ c₂ : ℝ,
        (IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) c₁ →
          IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) c₂ →
          c₁ ≤ c₂) ∧
        (IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) c₁ →
          IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) c₂ →
          c₁ ≤ c₂) := by sorry

end ReputationExit
