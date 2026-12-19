-- Prove2me | Theorems.hex_7c.hex_a6.Thm_HumanAIProd_proposition_D_3
-- name    : HumanAIProd.proposition_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:03.369983+00:00
-- url     : https://prove2.me/theorems/7ca62f5d-eeac-56cd-92d3-21c13dc0bfc3
-- title:
--   Proposition D.3 — constant verification accuracy gives a unimodal steady state
-- statement:
--   Let $p$ be a concave production function (Section 2 class), $c(e)=\gamma e$, $h(s,a)=s+a$, $\lambda>0$ an increasing transition function and $v(s)=v_0\in[1/2,1]$ constant. For every $\bar a\ge0$, $q\in[0,1]$, $\mu>0$ and $S\in\mathcal S$, the steady-state skill distribution $\pi(\mu,\bar a,q,S)$ is unimodal.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: λ(·) > 0 increasing (Section 5) → λ e > 0 for e ≥ 0 and StrictMonoOn λ [0, ∞); reason: Section 5 standing assumption, p. 17
--   - reading: the reliability q (Section 2: q ∈ [0, 1]; posteriors of Definition 5.1) → q ∈ [0, 1]; reason: the result fixes no range; at q ∈ {0, 1} with v = 1 a posterior is 0/0 exactly when its signal probability is 0, so the expected effort is well defined
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition D.3, p. 42

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Proposition D.3 (arXiv:2605.11350v2, p. 42). For a concave production function `p`,
`c(e) = γe`, `h(s, a) = s + a`, an increasing transition function `λ > 0` and a constant
verification accuracy `v(s) = v₀ ∈ [1/2, 1]`: for every `ā ≥ 0`, `q ∈ [0, 1]`, `μ > 0` and
`S ∈ 𝒮`, the steady state `π(μ, ā, q, S)` is unimodal. -/
theorem proposition_D_3 (p : ℝ → ℝ) (γ v0 : ℝ) (lam : ℝ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0))
    (hv0 : 1 / 2 ≤ v0) (hv1 : v0 ≤ 1) :
    ∀ abar q : ℝ, 0 ≤ abar → 0 ≤ q → q ≤ 1 → ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ),
      IsSkillSet N s → IsUnimodal N (piV p γ (fun _ => v0) lam μ abar q N s) := by sorry

end HumanAIProd
