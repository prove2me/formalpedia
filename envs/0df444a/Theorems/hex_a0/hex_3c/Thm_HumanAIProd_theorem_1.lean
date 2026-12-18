-- Prove2me | Theorems.hex_a0.hex_3c.Thm_HumanAIProd_theorem_1
-- name    : HumanAIProd.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:23.289012+00:00
-- url     : https://prove2.me/theorems/a03c3070-4cd8-5496-b0cd-42cf088014a4
-- title:
--   Theorem 1 — productivity gain and decline regions under skill development (corrected: the increasing phase in part 1 needs an unclipped I_m)
-- statement:
--   Let $p$ be a concave production function (Section 2 class: nonnegative, weakly increasing, concave, twice differentiable, $\limsup p(x)/x<\gamma$), $c(e)=\gamma e$ ($\gamma>0$), $h(s,a)=b(s)+w_1(s)w_2(a)$ with $b,w_1,w_2\ge0$ (weakly) increasing and differentiable (and $h$ increasing and differentiable in each argument, as in Section 2), $\lambda$ an increasing, concave, differentiable transition function with $\lambda>0$, and a skill set $S=(0\le s_1<\dots<s_N)$. Under full reliability, let $P(a)=\sum_k\pi_k(a)p^\star(s_k,a)$ be the steady-state productivity (3), with $\pi$ from (2) for up-rates $\lambda(e^\star(s_k,a))$ and down-rate $\mu$. Let $I_0=\{a\ge0:x^\star\le h(s_1,a)\}$, $I_N=\{a\ge0:h(s_N,a)<x^\star\}$ and $I_m=\{a\ge0:h(s_m,a)<x^\star\le h(s_{m+1},a)\}$ for $m\in[N-1]$.
--
--   Then there is $\bar\mu>0$ such that for every $\mu>\bar\mu$ and every $m\in\{0,\dots,N\}$ with $I_m\ne\emptyset$:
--   1. if $m\in[N-1]$ and $\Delta_m>0$, then $P$ has a decreasing region in $I_m$ (some $a_1<a_2$ in $I_m$ with $P$ strictly decreasing on $[a_1,a_2]$); if moreover $h(s_{m+1},0)\le x^\star$, then $P$ is increasing-then-decreasing on $I_m$: some $\tau\in I_m$, with points of $I_m$ to its left, has $P$ strictly increasing on $I_m\cap(-\infty,\tau]$ and strictly decreasing on $I_m\cap[\tau,\infty)$;
--   2. if $m\in\{0,N\}$, or $m\in[N-1]$ and $\Delta_m<0$, then $P$ is (weakly) increasing on $I_m$.
--
--   Here $\Delta_m$ is the semi-elasticity gap of Definition 3.1 at $g(s_m)$ (some $g_0\ge0$ with $h(s_m,g_0)=x^\star$), which requires $p(h(s_{m+1},g_0))>p(x^\star)$. The condition $h(s_{m+1},0)\le x^\star$ for the increasing phase in part 1 is not in the paper; see the differences below.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺), I₀ = [(g(s₁))⁺, ∞), I_N = [0, (g(s_N))⁺) with h(s, g(s)) = x⋆ → I_m = {a ≥ 0 : h(s_m, a) < x⋆ ≤ h(s_{m+1}, a)}, I₀ = {a ≥ 0 : x⋆ ≤ h(s₁, a)}, I_N = {a ≥ 0 : h(s_N, a) < x⋆}; reason: the same sets for h continuous and increasing in a; this also fixes g(s) = +∞ when h(s, ·) never reaches x⋆
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - reading: Theorem 1 / Proposition 3.6 / Lemmas 3.5, B.4: h(s, a) = b(s) + w₁(s)w₂(a) with b, w₁, w₂ ≥ 0 increasing and differentiable → the same, together with the Section 2 standing assumption that h is ≥ 0, increasing and differentiable in s and in a (IsInteraction); reason: the Section 2 assumption on h (p. 5) governs the whole paper; footnote 5 uses it
--   - encoding: Δ_m > 0 (resp. < 0) for Δ_m of Definition 3.1 at a = g(s_m); footnote 5 asserts the logarithm/denominator arguments are positive → some g₀ ≥ 0 with h(s_m, g₀) = x⋆ exists, p(h(s_{m+1}, g₀)) − p(x⋆) > 0, and Δ_m > 0 (resp. < 0) at g₀; reason: Δ_m is undefined when g(s_m) does not exist or the denominator vanishes; this only excludes cases where the source's quantity is undefined
--   - reading: 'increasing-then-decreasing on I_m' → IncThenDec: a turning point τ ∈ I_m with a nondegenerate strictly increasing phase and a strictly decreasing phase; reason: the full-strength reading; '(weakly) increasing' in part 2 is MonotoneOn
--   - correction: part 1: for every interior m with Δ_m > 0 and μ > μ̄, P is increasing-then-decreasing on I_m → part 1: for every interior m with Δ_m > 0 and μ > μ̄, P has a (strictly) decreasing region in I_m; it is increasing-then-decreasing on I_m when moreover h(s_{m+1}, 0) ≤ x⋆, i.e. the left endpoint of I_m is g(s_{m+1}) ≥ 0 rather than clipped to 0; reason: the proof shows only the sign of P'_- at the right endpoint (which gives the decreasing region in every case); when g(s_{m+1}) < 0, P can be strictly decreasing on all of I_m for every μ. Counterexample (N = 2, m = 1): s = (0, 5), b(s) = s, w₁(s) = 1 + s, w₂(a) = a, p = 1 − e^{−x}, γ = e^{−1} (x⋆ = 1), λ(e) = 1 + e. Here I₁ = [0, 1), Δ₁ ≈ 0.9997 > 0, and for every μ > 0.58 the numerator −μ(p(5 + 6a) − p(1)) + (2 − a)·6e^{−5−6a}(μ + 2 − a) of P' is negative on [0, 1), so P is strictly decreasing on I₁. Only the increasing phase fails in the clipped case, so only it carries the added condition
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Theorem 1, p. 9

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Theorem 1 (arXiv:2605.11350v2, p. 9), corrected. Let `p` be a concave production function,
`h(s, a) = b(s) + w₁(s) w₂(a)` with `b, w₁, w₂ ≥ 0` (weakly) increasing and differentiable (and
`h` increasing in `s` and `a`, Section 2), `c(e) = γe`, `λ` an increasing concave transition
function and `S = (s₁ < ⋯ < s_N)`. There is `μ̄ > 0` such that for every `μ > μ̄` and every
`m ∈ {0, …, N}` with `I_m ≠ ∅`:
1. if `m ∈ [N − 1]` and `Δ_m > 0`, `P` has a (strictly) decreasing region in `I_m`; if moreover
   `h(s_{m+1}, 0) ≤ x⋆` (the left endpoint of `I_m` is `g(s_{m+1}) ≥ 0`, not clipped at `0`; the
   condition added by the correction), `P` is increasing-then-decreasing on `I_m`;
2. if `m ∈ {0, N}` or `Δ_m < 0`, `P` is (weakly) increasing on `I_m`. -/
theorem theorem_1 (p b w1 w2 lam : ℝ → ℝ) (γ : ℝ) (N : ℕ) (s : ℕ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2)
    (hlam : IsTransition lam) (hS : IsSkillSet N s) :
    ∃ μbar : ℝ, 0 < μbar ∧ ∀ μ : ℝ, μbar < μ → ∀ m : ℕ, m ≤ N →
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m).Nonempty →
      ((1 ≤ m ∧ m < N ∧
          GapPos p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1))) →
        (∃ a1 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m,
          ∃ a2 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m, a1 < a2 ∧
            StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
              (Set.Icc a1 a2)) ∧
        (b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xstar p γ →
          IncThenDec (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
            (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m))) ∧
      ((m = 0 ∨ m = N ∨ (1 ≤ m ∧ m < N ∧
          GapNeg p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1)))) →
        MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m)) := by sorry

end HumanAIProd
