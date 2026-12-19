-- Prove2me | Theorems.hex_80.hex_0d.Thm_ProperEqExtensive_Sec4_argmax_mass_bounds
-- name    : ProperEqExtensive.Sec4.argmax_mass_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:03.656477+00:00
-- url     : https://prove2.me/theorems/800d3859-d995-5e52-8f96-36ac820fd8b2
-- title:
--   Lemma 4.3(1): the likeliest pure strategy through $\sigma$ carries between $x[\sigma]/N$ and $x[\sigma]$
-- statement:
--   Let $V\subset\{0,1\}^{\kappa}$ be a finite set of $0/1$ vectors (pure strategies, $N=|V|$), and let $\lambda\ge0$ be weights on $V$ with expectation $x=\sum_{s\in V}\lambda(s)\,s$. Fix a coordinate (sequence) $\sigma$. Let $s_\sigma\in V$ satisfy $s_\sigma[\sigma]=1$ and be a highest-weight vertex among those playing to $\sigma$, i.e. $\lambda(s)\le\lambda(s_\sigma)$ whenever $s[\sigma]=1$. Then
--
--   $$\lambda(s_\sigma)\ \le\ x[\sigma]\ \le\ N\,\lambda(s_\sigma),$$
--
--   equivalently $x[\sigma]\ge\lambda(s_\sigma)\ge x[\sigma]/N$.
--
--   This is the first claim of Lemma 4.3 in the proof of Theorem 4.2. There $\lambda$ is the behavioral distribution realizing an $\hat\varepsilon$-sequentially proper strategy $x^*$, and $s_\sigma$ is its most likely pure strategy through $\sigma$. The bound shows that these representative vertices carry a non-negligible share of the mass at $\sigma$, which is what lets the remainder of the proof treat them as anchors.
--
--   **Formalization Note** Vertices are functions `κ → ℝ` with all entries in $\{0,1\}$. The weights are an arbitrary nonnegative function `lam` and the expectation is `∑ s ∈ V, lam s • s`; the lemma does not need $\sum\lambda=1$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.3, item 1, p. 11 (PDF p. 13).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem argmax_mass_bounds {κ : Type} [Fintype κ] (V : Finset (κ → ℝ))
    (hV : ∀ s ∈ V, ∀ k, s k = 0 ∨ s k = 1) (lam : (κ → ℝ) → ℝ) (hlam : ∀ s ∈ V, 0 ≤ lam s)
    (σ : κ) (s0 : κ → ℝ) (hs0 : s0 ∈ V) (hs0σ : s0 σ = 1)
    (hmax : ∀ s ∈ V, s σ = 1 → lam s ≤ lam s0) :
    lam s0 ≤ (∑ s ∈ V, lam s • s) σ ∧ (∑ s ∈ V, lam s • s) σ ≤ V.card * lam s0 := by sorry

end ProperEqExtensive.Sec4
