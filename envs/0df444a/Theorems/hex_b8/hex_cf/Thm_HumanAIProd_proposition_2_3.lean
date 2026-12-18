-- Prove2me | Theorems.hex_b8.hex_cf.Thm_HumanAIProd_proposition_2_3
-- name    : HumanAIProd.proposition_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:38.06624+00:00
-- url     : https://prove2.me/theorems/b8cf3305-0ad3-543d-af4f-d5342ae2125a
-- title:
--   Proposition 2.3 — basic model: e⋆(s, a) = (x⋆ − h(s, a))⁺ and p⋆(s, a) = max(p(x⋆), p(h(s, a)))
-- statement:
--   Let $p$ be a production function of the Section 2 class (nonnegative, weakly increasing, concave, twice differentiable, $\limsup_{x\to\infty}p(x)/x<\gamma$), $c(e)=\gamma e$ with $\gamma>0$, and $h$ a skill–AI interaction function ($h\ge0$, increasing and differentiable in each argument). Let $x^\star$ be the largest maximizer of $p(x)-\gamma x$ over $x\ge0$. Then for every skill $s\ge0$ and AI level $a\ge0$ the (largest) utility-maximizing effort $e^\star(s,a)=\arg\max_{e\ge0}p(e+h(s,a))-\gamma e$ and productivity $p^\star(s,a)=p(e^\star(s,a)+h(s,a))$ are
--   $$e^\star(s,a)=(x^\star-h(s,a))^+,\qquad p^\star(s,a)=\max\big(p(x^\star),p(h(s,a))\big).$$
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition 2.3, p. 7

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Proposition 2.3 (arXiv:2605.11350v2, p. 7). In the basic model, for every skill `s ≥ 0` and
AI level `a ≥ 0`, the (largest) utility-maximizing effort is `e⋆(s, a) = (x⋆ − h(s, a))⁺` and the
productivity is `p⋆(s, a) = max(p(x⋆), p(h(s, a)))`. -/
theorem proposition_2_3 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h) (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    effort1 p h γ s a = max (xstar p γ - h s a) 0 ∧
      pstar1 p h γ s a = max (p (xstar p γ)) (p (h s a)) := by sorry

end HumanAIProd
