-- Prove2me | Theorems.hex_a6.hex_c0.Thm_CarbonPricingTraffic_claim_5_1_limit_step
-- name    : CarbonPricingTraffic.claim_5_1_limit_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:47:05.973533+00:00
-- url     : https://prove2.me/theorems/a6c04c7d-51bf-5cf6-afc3-a4e09461e52a
-- title:
--   Claim 5.1 (proof): limits of minimizers are minimizers
-- statement:
--   Let $F\subseteq\mathbb R^P$ be compact (the set of feasible flows). Let $(\lambda,x)\mapsto\Phi_\lambda(x)$ be jointly continuous, let $G:\mathbb R^P\to\mathbb R$ be continuous, and let $S\subseteq\mathbb R$ be closed. Let $(\lambda_i)_{i\in\mathbb N}$ converge to $\lambda^*$, and let $(x_i)_{i\in\mathbb N}$ be flows such that
--
--   1. $x_i\in F$ minimizes $\Phi_{\lambda_i}$ over $F$;
--   2. $G(x_i)\in S$.
--
--   Then there is a strictly increasing $\varphi:\mathbb N\to\mathbb N$ and a flow $x^*\in F$ such that $x_{\varphi(j)}\to x^*$, $x^*$ minimizes $\Phi_{\lambda^*}$ over $F$, and $G(x^*)\in S$.
--
--   This is the core of the proof of Claim 5.1: "Since the set of feasible flows is compact, there exists a subsequence $(x_{i_j})_j$ that converges to some feasible flow $x^*$. ... As the map $(\lambda,x)\mapsto\Phi_\lambda(x)$ is continuous, $x^*$ minimizes $\Phi_{\lambda^*}$ over $F$ ... since $G$ is continuous and $S$ is closed, we have $G(x^*)\in S$." Combined with Proposition 4.1 ($x\in WE(\lambda)$ iff $x$ minimizes $\Phi_\lambda$ over $F$), it shows that $L(S)$ is closed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Claim 5.1 (in the proof of Lemma 5.6), p. 34

import Mathlib

namespace CarbonPricingTraffic

/-- **The limit step in the proof of Claim 5.1** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34). Let `F ⊆ ℝ^P` be compact, let
`(λ, x) ↦ Φ_λ(x)` be jointly continuous and `G` continuous, and let `S` be closed. If
`λ_i → λ*`, each `x_i ∈ F` minimizes `Φ_{λ_i}` over `F`, and `G(x_i) ∈ S`, then some subsequence
of `(x_i)` converges to a flow `x* ∈ F` that minimizes `Φ_{λ*}` over `F` and satisfies
`G(x*) ∈ S`. -/
theorem claim_5_1_limit_step {P : Type} [Fintype P] (F : Set (P → ℝ)) (hF : IsCompact F)
    (Φ : ℝ → (P → ℝ) → ℝ) (hΦ : Continuous fun q : ℝ × (P → ℝ) => Φ q.1 q.2)
    (G : (P → ℝ) → ℝ) (hG : Continuous G) (S : Set ℝ) (hS : IsClosed S)
    (lam : ℕ → ℝ) (ls : ℝ) (x : ℕ → P → ℝ) (hl : Filter.Tendsto lam Filter.atTop (nhds ls))
    (hxF : ∀ n, x n ∈ F) (hmin : ∀ n, ∀ y ∈ F, Φ (lam n) (x n) ≤ Φ (lam n) y)
    (hGS : ∀ n, G (x n) ∈ S) :
    ∃ xs ∈ F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xs) ∧
      (∀ y ∈ F, Φ ls xs ≤ Φ ls y) ∧ G xs ∈ S := by sorry

end CarbonPricingTraffic
