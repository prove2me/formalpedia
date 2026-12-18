-- Prove2me | Theorems.hex_a3.hex_31.Thm_HumanAIProd_lemma_3_5
-- name    : HumanAIProd.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:56.295782+00:00
-- url     : https://prove2.me/theorems/a331e6a6-c8b5-5e48-b92e-8039b95bfbb4
-- title:
--   Lemma 3.5 — P is monotone or increasing-then-decreasing on I_m (corrected: the iff needs w₂'(g(s_m)) > 0)
-- statement:
--   Setting of Theorem 1 ($h(s,a)=b(s)+w_1(s)w_2(a)$), $m\in[N-1]$. Then:
--   1. the steady-state productivity $P$ is (weakly) increasing, (weakly) decreasing, or increasing-then-decreasing on $I_m$ (some $\tau\in I_m$, with points of $I_m$ on its left, has $P$ strictly increasing on $I_m\cap(-\infty,\tau]$ and strictly decreasing on $I_m\cap[\tau,\infty)$);
--   2. if $I_m\neq\emptyset$, its right endpoint is $R=g(s_m)$ (that is, $R\ge0$ and $h(s_m,R)=x^\star$) and $w_2'(R)>0$, then the left derivative $P'_-(R)$ exists, and $P$ has a decreasing region in $I_m$ (some $a_1<a_2$ in $I_m$ with $P$ strictly decreasing on $[a_1,a_2]$) if and only if $P'_-(R)<0$.
--
--   The condition $w_2'(R)>0$ is not in the paper. Without it the "only if" direction fails. Take $N=2$, $s_1=0$, $s_2=1$, $b(s)=s$, $w_1(s)=1+s$, $w_2(a)=(a-1)^3+1$, $p(x)=1-e^{-x}$, $\gamma=e^{-1}$ (so $x^\star=1$, $R=1$), $\lambda(e)=1+e$ and $\mu=1$. Then $P$ is strictly decreasing on a left neighbourhood of $1$ inside $I_1=[0,1)$, while $P'_-(1)=0$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺), I₀ = [(g(s₁))⁺, ∞), I_N = [0, (g(s_N))⁺) with h(s, g(s)) = x⋆ → I_m = {a ≥ 0 : h(s_m, a) < x⋆ ≤ h(s_{m+1}, a)}, I₀ = {a ≥ 0 : x⋆ ≤ h(s₁, a)}, I_N = {a ≥ 0 : h(s_N, a) < x⋆}; reason: the same sets for h continuous and increasing in a; this also fixes g(s) = +∞ when h(s, ·) never reaches x⋆
--   - reading: Theorem 1 / Proposition 3.6 / Lemmas 3.5, B.4: h(s, a) = b(s) + w₁(s)w₂(a) with b, w₁, w₂ ≥ 0 increasing and differentiable → the same, together with the Section 2 standing assumption that h is ≥ 0, increasing and differentiable in s and in a (IsInteraction); reason: the Section 2 assumption on h (p. 5) governs the whole paper; footnote 5 uses it
--   - reading: 'P is either monotone or increasing-then-decreasing on I_m' → MonotoneOn ∨ AntitoneOn ∨ IncThenDec (strict phases, nondegenerate increasing phase); reason: P is constant on I_m when p is flat beyond x⋆, so 'monotone' must be weak
--   - encoding: 'a decreasing region of P exists within I_m' → some a₁ < a₂ in I_m with P strictly decreasing on [a₁, a₂]; reason: a nondegenerate interval of strict decrease
--   - encoding: P'_-(a) at the right endpoint of I_m, well defined by footnote 7 → HasDerivWithinAt P d (Iic R) R, asserted to exist; reason: footnote 7 asserts the limit exists
--   - correction: a decreasing region exists iff P'_-(R) < 0, with no condition on w₂'(R) → the iff is stated under the added hypothesis w₂'(R) > 0; reason: P'(a) = (9)·w₂'(a)/D(a) (p. 32), so P'_-(R) = 0 when w₂'(R) = 0 even when P decreases near R. Counterexample: N = 2, s = (0, 1), b(s) = s, w₁(s) = 1 + s, w₂(a) = (a − 1)³ + 1, p = 1 − e^{−x}, γ = e^{−1}, λ(e) = 1 + e, μ = 1. The paper asserts w₂' > 0 'as h is increasing' (p. 31), and the added hypothesis is exactly that assertion at R
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma 3.5, p. 10

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Lemma 3.5 (arXiv:2605.11350v2, p. 10), corrected. For `h(s, a) = b(s) + w₁(s) w₂(a)` and
`m ∈ [N − 1]`, the productivity `P` is (weakly) monotone or increasing-then-decreasing on `I_m`.
Moreover, if `I_m` is nonempty with right endpoint `R = g(s_m)` and `w₂'(R) > 0` (the condition
added by the correction; the paper asserts `w₂' > 0` on p. 31), the left derivative `P'_-(R)`
exists and a decreasing region of `P` exists within `I_m` iff `P'_-(R) < 0`. -/
theorem lemma_3_5 (p b w1 w2 lam : ℝ → ℝ) (γ μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    (MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m) ∨
        AntitoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m) ∨
        IncThenDec (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m)) ∧
      ∀ R : ℝ, (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m).Nonempty →
        IsGEnd (fun s a => b s + w1 s * w2 a) (xstar p γ) (s m) R → 0 < deriv w2 R →
        ∃ d : ℝ, HasDerivWithinAt (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s) d
            (Set.Iic R) R ∧
          ((∃ a1 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m,
              ∃ a2 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m, a1 < a2 ∧
                StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
                  (Set.Icc a1 a2)) ↔ d < 0) := by sorry

end HumanAIProd
