-- Prove2me | Theorems.hex_77.hex_d0.Thm_HumanAIProd_proposition_3_2
-- name    : HumanAIProd.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:45.759677+00:00
-- url     : https://prove2.me/theorems/77d02709-e3a5-5dab-a69a-459b50f2c7a0
-- title:
--   Proposition 3.2 — the steady-state productivity ratio P(a_h)/P(a_ℓ) can be arbitrarily small
-- statement:
--   For every $\varepsilon>0$, every $N\ge2$ and every skill set $0=s_1<s_2<\dots<s_N$ there exist a concave production function $p$ (Section 2 class, twice differentiable as in footnote 6), a linear cost $c(e)=\gamma e$ with $\gamma>0$, a concave (increasing, positive, differentiable) transition function $\lambda$ and a decay rate $\mu>0$ such that, with $h(s,a)=s+a$, $\inf_{a_\ell<a_h}P(a_h)/P(a_\ell)\le\varepsilon$. Equivalently, there are AI levels $0\le a_\ell<a_h$ with $P(a_\ell)>0$ and $P(a_h)\le\varepsilon P(a_\ell)$.
--
--   Differences from the source:
--   - reading: 'concave production function' in an existential statement → the Section 2 class (nonnegative, weakly increasing, concave, twice differentiable, limsup p(x)/x < γ); reason: footnote 6 states the result for a twice differentiable function; the piecewise linear witness of the proof is smoothed
--   - encoding: inf over a_ℓ < a_h of the productivity ratio is ≤ ε → a witnessing pair 0 ≤ a_ℓ < a_h with positive productivity at a_ℓ and productivity at a_h ≤ ε · productivity at a_ℓ; reason: for a statement quantified over every ε > 0 the two are equivalent (apply the witness form with ε/2); the positivity guard excludes the undefined ratio 0/0, and AI levels are ≥ 0 as in Section 2
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition 3.2, p. 9

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Proposition 3.2 (arXiv:2605.11350v2, p. 9). For every `ε > 0`, `N ≥ 2` and skill set
`0 = s₁ < s₂ < ⋯ < s_N` there are a concave production function `p` (the Section 2 class, twice
differentiable, footnote 6), a linear cost `γe`, a concave transition function `λ` and a decay
rate `μ > 0` such that, with `h(s, a) = s + a`, `inf_{a_ℓ < a_h} P(a_h)/P(a_ℓ) ≤ ε`; stated with a
witnessing pair `0 ≤ a_ℓ < a_h`, `P(a_ℓ) > 0`, `P(a_h) ≤ ε P(a_ℓ)`. -/
theorem proposition_3_2 (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (s : ℕ → ℝ)
    (hS : IsSkillSet N s) (hs1 : s 1 = 0) :
    ∃ (p : ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ),
      0 < γ ∧ IsProductionFn p γ ∧ IsTransition lam ∧ 0 < μ ∧
      ∃ al ah : ℝ, 0 ≤ al ∧ al < ah ∧
        0 < prodSS p (fun s a => s + a) γ lam μ N s al ∧
        prodSS p (fun s a => s + a) γ lam μ N s ah ≤
          ε * prodSS p (fun s a => s + a) γ lam μ N s al := by sorry

end HumanAIProd
