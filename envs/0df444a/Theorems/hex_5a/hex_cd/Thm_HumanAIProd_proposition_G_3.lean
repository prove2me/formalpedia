-- Prove2me | Theorems.hex_5a.hex_cd.Thm_HumanAIProd_proposition_G_3
-- name    : HumanAIProd.proposition_G_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:21.49798+00:00
-- url     : https://prove2.me/theorems/5acd7372-161b-5463-ab51-708e1e156d90
-- title:
--   Proposition G.3 — welfare: U decreasing at the right end of I₁ under Condition G.2, else increasing
-- statement:
--   Let $p$ be of the Section 2 class, $c(e)=\gamma e$, $\lambda$ a concave transition function, $h(s,a)=s+a$, two states $0\le s_1<s_2$ and $\mu>0$; $U(a)=\pi_1(a)u^\star(s_1,a)+\pi_2(a)u^\star(s_2,a)$ with $u^\star(s,a)=\max_{e\ge0}p(s+e+a)-\gamma e$.
--   1. If Condition G.2 holds, $U$ is decreasing at the right endpoint $x^\star-s_1$ of $I_1$ (there is $\tau<x^\star-s_1$ with $U$ strictly decreasing on $(\tau,x^\star-s_1]$, for $a\ge0$) and (weakly) increasing on $I_0$ and on $I_2$.
--   2. Otherwise $U$ is (weakly) increasing on $[0,\infty)$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺), I₀ = [(g(s₁))⁺, ∞), I_N = [0, (g(s_N))⁺) with h(s, g(s)) = x⋆ → I_m = {a ≥ 0 : h(s_m, a) < x⋆ ≤ h(s_{m+1}, a)}, I₀ = {a ≥ 0 : x⋆ ≤ h(s₁, a)}, I_N = {a ≥ 0 : h(s_N, a) < x⋆}; reason: the same sets for h continuous and increasing in a; this also fixes g(s) = +∞ when h(s, ·) never reaches x⋆
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: 'P is decreasing on (τ, endpoint]' → StrictAntiOn on (τ, endpoint] ∩ [0, ∞); reason: AI levels are ≥ 0 (Section 2); the proofs give P' < 0 on the interval
--   - reading: 'U(a) is decreasing at the right endpoint of I₁' → some τ < x⋆ − s₁ with U strictly decreasing on (τ, x⋆ − s₁] ∩ [0, ∞); reason: the proof shows U'_-(x⋆ − s₁) < 0 with a decreasing numerator
--   - encoding: Condition G.2: Δ^U₁ > √(4γp'(x⋆ + s₂ − s₁))/(p(x⋆ + s₂ − s₁) − p(x⋆)) and μ ∈ (μ⁻₂, μ⁺₂) → Δp > 0, Δ^U₁·Δp > √(4γp'(x⋆ + s₂ − s₁)) and μ⁻₂ < μ < μ⁺₂; reason: Δ^U₁ divides by Δp; the condition only excludes the case Δp = 0 where it is undefined
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition G.3, p. 55

import Definitions.hex_6d.hex_01.Def_HumanAIProd_Welfare

namespace HumanAIProd

open Set

/-- Proposition G.3 (arXiv:2605.11350v2, p. 55). Concave production function `p`, `c(e) = γe`,
concave transition function `λ`, `h(s, a) = s + a`, two states `0 ≤ s₁ < s₂`, `μ > 0`.
1. If Condition G.2 holds, the steady-state welfare `U(a)` is decreasing at the right endpoint
   `x⋆ − s₁` of `I₁` (there is `τ < x⋆ − s₁` with `U` strictly decreasing on `(τ, x⋆ − s₁]`,
   within `a ≥ 0`), and (weakly) increasing on `I₀` and `I₂`.
2. Otherwise `U(a)` is (weakly) increasing on `[0, ∞)`. -/
theorem proposition_G_3 (p : ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ s1 s2 : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hlam : IsTransition lam) (hμ : 0 < μ) (hs1 : 0 ≤ s1)
    (hs12 : s1 < s2) :
    (ConditionG2 p lam γ (xstar p γ) s1 s2 μ →
        (∃ τ : ℝ, τ < xstar p γ - s1 ∧
          StrictAntiOn (welfare p γ lam μ s1 s2) (Ioc τ (xstar p γ - s1) ∩ Ici 0)) ∧
        MonotoneOn (welfare p γ lam μ s1 s2)
          (Imid (fun s a => s + a) (xstar p γ) 2 (twoSkills s1 s2) 0) ∧
        MonotoneOn (welfare p γ lam μ s1 s2)
          (Imid (fun s a => s + a) (xstar p γ) 2 (twoSkills s1 s2) 2)) ∧
      (¬ ConditionG2 p lam γ (xstar p γ) s1 s2 μ →
        MonotoneOn (welfare p γ lam μ s1 s2) (Ici 0)) := by sorry

end HumanAIProd
