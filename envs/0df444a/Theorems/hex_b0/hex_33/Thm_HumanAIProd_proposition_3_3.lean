-- Prove2me | Theorems.hex_b0.hex_33.Thm_HumanAIProd_proposition_3_3
-- name    : HumanAIProd.proposition_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:16.561192+00:00
-- url     : https://prove2.me/theorems/b033ceb6-9d5a-59bc-9e0b-bc8ffa498bfe
-- title:
--   Proposition 3.3 — higher AI assistance shifts the steady-state skill distribution down (first-order dominance)
-- statement:
--   Let $p$ be a production function of the Section 2 class, $h$ a skill–AI interaction function, $c(e)=\gamma e$ ($\gamma>0$), $\lambda$ a transition function ($\lambda>0$, increasing, concave, differentiable on $[0,\infty)$), $\mu>0$ and $S=(0\le s_1<\dots<s_N)$. Under full reliability let $\pi(a)$ be the steady state (2) with up-rates $\lambda(e^\star(s_i,a))$ and down-rate $\mu$. For AI levels $0\le a_\ell<a_h$ and every $k\in[N]$,
--   $$\sum_{i=1}^k\pi_i(a_\ell)\le\sum_{i=1}^k\pi_i(a_h).$$
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition 3.3, p. 10

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Proposition 3.3 (arXiv:2605.11350v2, p. 10). Under full reliability, for AI levels
`0 ≤ a_ℓ < a_h` the steady state under `a_ℓ` first-order stochastically dominates the one under
`a_h`: `∑_{i=1}^k π_i(a_ℓ) ≤ ∑_{i=1}^k π_i(a_h)` for every `k ∈ [N]`. -/
theorem proposition_3_3 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (al ah : ℝ) (hal : 0 ≤ al) (hlh : al < ah) (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
    ∑ i ∈ Finset.Icc 1 k, piSS p h γ lam μ N s al i ≤
      ∑ i ∈ Finset.Icc 1 k, piSS p h γ lam μ N s ah i := by sorry

end HumanAIProd
