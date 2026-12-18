-- Prove2me | Theorems.hex_75.hex_f8.Thm_KIIDEdgeMatch_lemma_3_8
-- name    : KIIDEdgeMatch.lemma_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:44.269827+00:00
-- url     : https://prove2.me/theorems/75f8a116-c7d3-5e40-811e-c7d11c8a2ced
-- title:
--   Lemma 3.8 — ODE comparison: E[w(k)] ≥ n·f(k/m) while E[w(k)] < ((1 − ϵ)/2)n
-- statement:
--   **Lemma 3.8.** Standing assumptions of §3.2 (p. 12–13): the type-graph admits a perfect matching, $\epsilon>0$ and $\mathrm{LP}^*\ge(1-\epsilon)\,n$. Let $\rho\in[0,1]$ and let $M^*$ be a maximum matching. Let $f$ with $f(0) = 0$ be a function of $x\in[0,1)$ with $f'(x) = b(f(x))$, where $b(z) = (1-z)\ln\frac{1-z}{\epsilon+z} + (e^\rho-1)(1-2z)$. For any $k\ge0$ (with $k<m$, so that $k/m\in[0,1)$) where $\mathbb E[w(k)] < \frac{1-\epsilon}{2}\,n$, we have $\mathbb E[w(k)] \ge n\cdot f(k/m)$.
--
--   Differences from the source:
--   - encoding: f′(x) = b(f(x)) on [0, 1) → `HasDerivWithinAt f (b (f x)) [0, 1) x` for x ∈ [0, 1) (right derivative at 0); reason: the domain of f is [0, 1)
--   - encoding: b(z) with ln((1 − z)/(ϵ + z)) → hypothesis f(x) ∈ (−ϵ, 1) for x ∈ [0, 1); reason: b is defined only for z ∈ (−ϵ, 1); the solution with f(0) = 0 increases towards the zero of b below 1, so the hypothesis only excludes undefined cases
--   - encoding: for any k ≥ 0, f(k/m) → k < m; reason: f(k/m) is defined only for k/m ∈ [0, 1)
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.8, p. 14 (PDF 15); proof p. 25 (PDF 26)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.8** (arXiv:2606.16537v1, p. 14, PDF 15), Section 3.2 (the type-graph admits a perfect
matching, `LP* ≥ (1 − ϵ)·n`, `ϵ > 0`, `ρ ∈ [0, 1]`, any maximum matching `M*`): let `f` with
`f(0) = 0` be a function on `[0, 1)` with `f′(x) = b(f(x))`, where
`b(z) = (1 − z)·ln((1 − z)/(ϵ + z)) + (e^ρ − 1)·(1 − 2z)`. For any `k ≥ 0` (with `k/m ∈ [0, 1)`)
where `E[w(k)] < ((1 − ϵ)/2)·n`, we have `E[w(k)] ≥ n · f(k/m)`. -/
theorem lemma_3_8 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (ϵ : ℝ) (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (M : Finset E) (hM : G.IsMaxMatching M)
    (f : ℝ → ℝ) (hf₀ : f 0 = 0) (hfdom : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x ∈ Set.Ioo (-ϵ) 1)
    (hf : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f (bODE ϵ ρ (f x)) (Set.Ico 0 1) x)
    (k : ℕ) (hk : k < G.m) (hw : G.expectList k (G.w M ρ) < (1 - ϵ) / 2 * G.nu) :
    (G.nu : ℝ) * f ((k : ℝ) / G.m) ≤ G.expectList k (G.w M ρ) := by sorry

end KIIDEdgeMatch
