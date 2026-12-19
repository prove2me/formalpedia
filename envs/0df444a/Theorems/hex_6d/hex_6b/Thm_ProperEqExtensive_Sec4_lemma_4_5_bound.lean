-- Prove2me | Theorems.hex_6d.hex_6b.Thm_ProperEqExtensive_Sec4_lemma_4_5_bound
-- name    : ProperEqExtensive.Sec4.lemma_4_5_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:27.780896+00:00
-- url     : https://prove2.me/theorems/6d6b7d51-61ff-57e9-b0dc-d298a8eb6efb
-- title:
--   Lemma 4.5 inequality chain: $\lambda(s)\le\hat\varepsilon x[\sigma]\Rightarrow\lambda(s)\le\lambda(s_\sigma)/(2Nd)$
-- statement:
--   Let $V\subset\{0,1\}^{\kappa}$ be a finite set of $0/1$ vertices with $N=|V|$, let $\lambda\ge0$ be weights on $V$ with expectation $x=\sum_{t\in V}\lambda(t)\,t$, and fix a coordinate $\sigma$. Let $s_\sigma\in V$ be a highest-weight vertex among those with $s_\sigma[\sigma]=1$. Let $d\ge1$ and $0\le\hat\varepsilon\le\frac{1}{2N^2d}$. If a point $s$ satisfies $\lambda(s)\le\hat\varepsilon\,x[\sigma]$, then
--
--   $$\lambda(s)\ \le\ \frac{\lambda(s_\sigma)}{2Nd}.$$
--
--   This is the chain of inequalities that proves Lemma 4.5 in the proof of Theorem 4.2. There, $\lambda(s)\le\hat\varepsilon\,x^*[\sigma]$ comes from Lemma 4.3(2) for a vertex $s$ that is strictly worse than its anchors, and the conclusion is $\lambda(s)\le\bar\lambda(s)$. The lemma isolates the quantitative step
--
--   $$\lambda(s)\le\hat\varepsilon\,x[\sigma]\le N\hat\varepsilon\,\lambda(s_\sigma)\le\frac{\lambda(s_\sigma)}{2Nd},$$
--
--   whose middle inequality is Lemma 4.3(1).
--
--   **Formalization Note** The weights are a nonnegative function `lam`, and $d$ is a positive natural number (the paper's number of sequences).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.5 and its proof, p. 12 (PDF p. 14), using Lemma 4.3 items 1-2, p. 11.

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_5_bound {κ : Type} [Fintype κ] (V : Finset (κ → ℝ))
    (hV : ∀ s ∈ V, ∀ k, s k = 0 ∨ s k = 1) (lam : (κ → ℝ) → ℝ) (hlam : ∀ s ∈ V, 0 ≤ lam s)
    (σ : κ) (s0 : κ → ℝ) (hs0 : s0 ∈ V) (hs0σ : s0 σ = 1)
    (hmax : ∀ s ∈ V, s σ = 1 → lam s ≤ lam s0) (d : ℕ) (hd : 0 < d) (εh : ℝ) (hεh0 : 0 ≤ εh)
    (hεh : εh ≤ 1 / (2 * (V.card : ℝ) ^ 2 * d)) (s : κ → ℝ)
    (hs : lam s ≤ εh * (∑ t ∈ V, lam t • t) σ) :
    lam s ≤ lam s0 / (2 * V.card * d) := by sorry

end ProperEqExtensive.Sec4
