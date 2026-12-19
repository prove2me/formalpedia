-- Prove2me | Theorems.hex_5b.hex_94.Thm_HumanAIProd_lemma_F_2
-- name    : HumanAIProd.lemma_F_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:44.582505+00:00
-- url     : https://prove2.me/theorems/5b94fbd2-e6db-596c-88f7-8417be2dc57c
-- title:
--   Lemma F.2 — forward-looking effort e⋆_δ(s₁, a) decreases in a while e⋆_δ(s₁, a) < s₂ − s₁
-- statement:
--   Forward-looking model of Appendix F.1: $p$ of the Section 2 class, $c(e)=\gamma e$, $h(s,a)=s+a$, $\lambda$ increasing, concave and twice differentiable, two states $0\le s_1<s_2$, $\delta>0$, $\mu>0$. For every solution $(V_1,V_2)$ of the HJB system (18)–(19) satisfying footnote 14, with $\rho_\delta=V_2-V_1$ and $e^\star_\delta(s_1,a)=\arg\max_{e\ge0}p(s_1+e+a)-\gamma e+\lambda(e)\rho_\delta(a)$: on every interval $[a,b]\subseteq[0,\infty)$ of AI levels on which $e^\star_\delta(s_1,\cdot)<s_2-s_1$, the effort $e^\star_\delta(s_1,\cdot)$ is (weakly) decreasing.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: V_δ(s, a) = max over effort policies of the discounted utility (p. 50) → every solution (V₁, V₂) of the HJB system (18)–(19) for a ≥ 0, maxima attained; reason: the analysis of Appendix F uses only (18)–(19); Remark F.1's uniqueness is not proved, so the statement covers every solution
--   - encoding: footnote 14: limsup_{x→∞} (p(x) + ρλ(x))/x < γ → for each a ≥ 0, p(x) + ρ_δ(a)λ(x) ≤ c x for large x, some c < γ; reason: the assumption is needed for the ρ that occur, ρ = ρ_δ(a)
--   - reading: λ increasing, concave and twice differentiable (Appendix F.1, p. 51) → IsTransition λ (positive, strictly increasing, concave, differentiable) and deriv λ differentiable; reason: Section 2 and Appendix F.1 standing assumptions
--   - reading: 'for a with e⋆_δ(s₁, a) < s₂ − s₁, e⋆_δ(s₁, a) is decreasing in a' → on every interval of a on which e⋆_δ(s₁, ·) < s₂ − s₁, e⋆_δ(s₁, ·) is weakly decreasing; reason: the claim is local to the region e⋆_δ < s₂ − s₁; the effort can be 0 on a whole interval, so decreasing is weak
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma F.2, p. 52

import Definitions.hex_80.hex_0e.Def_HumanAIProd_Forward

namespace HumanAIProd

open Set

/-- Lemma F.2 (arXiv:2605.11350v2, p. 52). Forward-looking model with a concave production
function `p`, `c(e) = γe`, `λ` increasing, concave and twice differentiable, two states
`0 ≤ s₁ < s₂`, `δ > 0` and `μ > 0`, for every solution `(V₁, V₂)` of the HJB system (18)–(19)
satisfying footnote 14: the forward-looking effort `e⋆_δ(s₁, a)` is (weakly) decreasing in `a` on
every interval of AI levels on which `e⋆_δ(s₁, a) < s₂ − s₁`. -/
theorem lemma_F_2 (p lam : ℝ → ℝ) (γ s1 s2 δ μ : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hlam : IsTransition lam) (hlam2 : Differentiable ℝ (deriv lam)) (hs1 : 0 ≤ s1)
    (hs12 : s1 < s2) (hδ : 0 < δ) (hμ : 0 < μ) (V1 V2 : ℝ → ℝ)
    (hV : IsHJB p lam γ s1 s2 δ μ V1 V2) (h14 : Footnote14 p lam γ (rhoGap V1 V2)) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∀ c ∈ Icc a b, effortD p lam γ s1 (rhoGap V1 V2) c < s2 - s1) →
      effortD p lam γ s1 (rhoGap V1 V2) b ≤ effortD p lam γ s1 (rhoGap V1 V2) a := by sorry

end HumanAIProd
