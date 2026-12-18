-- Prove2me | Theorems.hex_91.hex_47.Thm_HumanAIProd_proposition_E_3
-- name    : HumanAIProd.proposition_E_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:21.496484+00:00
-- url     : https://prove2.me/theorems/91477030-5b49-5e93-a681-ee8d8f8a49ae
-- title:
--   Proposition E.3 — convex costs, two states: P decreasing just left of x⋆_c − s₁ under Condition E.2
-- statement:
--   Under the Appendix E standing assumptions with $h(s,a)=s+a$, let $\lambda>0$ be an increasing differentiable transition function, $\mu>0$ and two states $0\le s_1<s_2$. Suppose $x^\star_c<\infty$ and $s_1<x^\star_c$. If Condition E.2 holds, there exists $\tau<x^\star_c-s_1$ such that the steady-state productivity $P(a)=\frac{\mu}{\mu+\lambda(e^\star(s_1,a))}p^\star(s_1,a)+\frac{\lambda(e^\star(s_1,a))}{\mu+\lambda(e^\star(s_1,a))}p^\star(s_2,a)$ is (strictly) decreasing on $(\tau,x^\star_c-s_1]$ (for $a\ge0$).
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: lim_{x→∞} p'(x) < lim_{x→∞} c'(x) → p'(x) < c'(e) for some x, e ≥ 0; reason: p' decreases and c' increases to its limit, so inf p' < sup c' is the same statement
--   - encoding: x⋆_c = sup{x : p'(x) ≥ c'(0)} with x⋆_c < ∞ → IsGreatest {x ≥ 0 | c'(0) ≤ p'(x)} xc; reason: the set is closed (p' continuous), so a finite supremum is attained; skills and inputs are ≥ 0
--   - encoding: 'P is decreasing on (τ, endpoint]' → StrictAntiOn on (τ, endpoint] ∩ [0, ∞); reason: AI levels are ≥ 0 (Section 2); the proofs give P' < 0 on the interval
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: Condition E.2: z₀ + z₂μ² < z₁μ → c''(0) − p''(x⋆_c) > 0 together with z₀ + z₂μ² < z₁μ; reason: the z's divide by c''(0) − p''(x⋆_c) ≥ 0; the condition only excludes the case where the source's z's are undefined
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition E.3, p. 46

import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex

namespace HumanAIProd

open Set

/-- Proposition E.3 (arXiv:2605.11350v2, p. 46). Under the Appendix E standing assumptions, with
an increasing differentiable transition function `λ > 0`, `μ > 0` and two states `0 ≤ s₁ < s₂`,
suppose `x⋆_c < ∞` and `s₁ < x⋆_c`. If Condition E.2 holds, there is `τ < x⋆_c − s₁` such that the
steady-state productivity `P(a)` is (strictly) decreasing on `(τ, x⋆_c − s₁]` (within `a ≥ 0`). -/
theorem proposition_E_3 (p c lam : ℝ → ℝ) (μ s1 s2 xc : ℝ) (hpc : IsConvexModel p c)
    (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0))
    (hlamd : Differentiable ℝ lam) (hμ : 0 < μ) (hs1 : 0 ≤ s1) (hs12 : s1 < s2)
    (hxc : IsCritConvex p c xc) (hs1x : s1 < xc) (hE2 : ConditionE2 p c lam xc s1 s2 μ) :
    ∃ τ : ℝ, τ < xc - s1 ∧ StrictAntiOn (prodC p c lam μ s1 s2) (Ioc τ (xc - s1) ∩ Ici 0) := by sorry

end HumanAIProd
