-- Prove2me | Theorems.hex_99.hex_8a.Thm_HumanAIProd_proposition_B_1
-- name    : HumanAIProd.proposition_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:01.935848+00:00
-- url     : https://prove2.me/theorems/998a4b1c-1097-5b97-a42f-0483314b604f
-- title:
--   Proposition B.1 — positive semi-elasticity gap beyond a skill threshold (corrected: b unbounded, w'(g(s_m)) > 0)
-- statement:
--   Let $p$ be of the Section 2 class with $c(e)=\gamma e$, $\lambda$ a concave transition function, $s_1<\dots<s_m$ ($m\ge1$, $s_1\ge0$) the first $m$ states, and $h(s,a)=\varphi(b(s)+w(a))$ with $b,w$ increasing on $[0,\infty)$, $\varphi$ differentiable and increasing, and $h$ satisfying the Section 2 assumptions. Let $g_0=g(s_m)\ge0$ ($h(s_m,g_0)=x^\star$). Suppose $\tilde p=p\circ\varphi$ is concave on $[b(0)+w(0),\infty)$ and either $\lim_{u\to\infty}\tilde p(u)=\infty$, or $\tilde p'>0$ there with $\lim_{u\to\infty}\tilde p'(u)=0$. Assume further that $b$ is unbounded above and $w'(g_0)>0$. Then there is $\bar s>s_m$ such that for every next state $s_{m+1}>s_m$,
--   $$\Delta_m>0\iff s_{m+1}>\bar s,$$
--   where $\Delta_m$ is the semi-elasticity gap of Definition 3.1 evaluated at $g_0$. The last two assumptions are not in the paper; see the differences below.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: the next state s_{m+1} and Δ_m as a function of it → a free variable t > s_m in the slot of s_{m+1} of Δ_m (deltaGap … t g₀); reason: the proposition quantifies over the (m+1)-st state with s₁, …, s_m fixed
--   - encoding: the domain of p̃ = p ∘ φ → [b(0) + w(0), ∞), the range of b(s) + w(a) on s, a ≥ 0; reason: p̃ is only evaluated there
--   - correction: b, w increasing and φ differentiable increasing suffice → b unbounded above and w'(g(s_m)) > 0 are added; reason: the proof's limit (7) needs b(s_{m+1}) → ∞, and the proof divides by w'(g(s_m)) > 0 (p. 27). Counterexample for bounded b: φ = id, b(s) = 1 − e^{−s}, w(a) = a, p = 1 − e^{−x}, γ = e^{−1} (x⋆ = 1), λ(e) = 2 + e, m = 1, s₁ = 0 (g(s₁) = 1): Δ₁(t) = 1/2 − 1/(e^{b(t)} − 1) < 1/2 − 1/(e − 1) < 0 for every t > 0, so no threshold exists. Counterexample for w'(g(s_m)) = 0: w(a) = (a − 1)³ + 1 with g(s_m) = 1 gives Δ_m = 0 for every s_{m+1}. (φ' > 0 on the domain of p̃ is not added: it follows from p̃' = (p' ∘ φ)φ' > 0, which the vanishing-derivative condition states and which concavity and unboundedness imply.)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition B.1, p. 27

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

open Set Filter

/-- Proposition B.1 (arXiv:2605.11350v2, p. 27), corrected. Let `λ` be a concave transition
function, `c(e) = γe`, `s₁ < ⋯ < s_m` the first `m` states, and `h(s, a) = φ(b(s) + w(a))` with
`b, w` increasing and `φ` differentiable and increasing. Suppose `p̃ = p ∘ φ` is concave and either
unbounded (`p̃(u) → ∞`) or has a vanishing derivative (`p̃' > 0`, `p̃'(u) → 0`). Under the added
conditions that `b` is unbounded above and `w'(g(s_m)) > 0` (the correction), there is
`s̄ > s_m` such that for every next state `s_{m+1} > s_m`, `Δ_m > 0` iff `s_{m+1} > s̄`.
The domain of `p̃` is `[b(0) + w(0), ∞)`, the range of `b(s) + w(a)` on `s, a ≥ 0`. -/
theorem proposition_B_1 (p φ b w lam : ℝ → ℝ) (γ : ℝ) (m : ℕ) (s : ℕ → ℝ) (g0 : ℝ)
    (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => φ (b s + w a)))
    (hb : StrictMonoOn b (Ici 0)) (hw : StrictMonoOn w (Ici 0))
    (hφ : StrictMono φ) (hφd : Differentiable ℝ φ) (hlam : IsTransition lam)
    (hm : 1 ≤ m) (hs0 : 0 ≤ s 1) (hs : ∀ i, 1 ≤ i → i < m → s i < s (i + 1))
    (hconc : ConcaveOn ℝ (Ici (b 0 + w 0)) (p ∘ φ))
    (hcond : Tendsto (p ∘ φ) atTop atTop ∨
      ((∀ u, b 0 + w 0 ≤ u → 0 < deriv (p ∘ φ) u) ∧ Tendsto (deriv (p ∘ φ)) atTop (nhds 0)))
    (hg0 : IsGEnd (fun s a => φ (b s + w a)) (xstar p γ) (s m) g0)
    (hbu : ∀ M : ℝ, ∃ t, 0 ≤ t ∧ M < b t) (hw' : 0 < deriv w g0) :
    ∃ sbar : ℝ, s m < sbar ∧ ∀ t : ℝ, s m < t →
      (0 < deltaGap p (fun s a => φ (b s + w a)) lam (xstar p γ) s m t g0 ↔ sbar < t) := by sorry

end HumanAIProd
