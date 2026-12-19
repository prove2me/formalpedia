-- Prove2me | Theorems.hex_aa.hex_65.Thm_CarbonPricingTraffic_section_6_price_sampling
-- name    : CarbonPricingTraffic.section_6_price_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:58:21.078637+00:00
-- url     : https://prove2.me/theorems/aa659d98-c05e-5dbf-a4ad-0e9d5217fa88
-- title:
--   Sampling the emission curve: bracketing and few coarse intervals
-- statement:
--   The emission curves of the computational study are drawn from finitely many prices: "For each plot, we sample 101 prices $\lambda$" (Section 6, p. 35). This theorem explains why such sampling loses little information. The emission curve is monotone (Lemma 4.1), so unsampled prices are bracketed by their neighbours, and only a few sample intervals can hide a large change.
--
--   **Setting.** Let the travel times $\tau$ have a convex potential (Definition 4.1), and let $g_{i,p}\ge0$ be a constant single externality with total externality $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. Let
--   $$0\le\lambda_0<\lambda_1<\lambda_2<\cdots$$
--   be sampled prices, let $x_k\in\mathrm{WE}(\lambda_k)$ be the equilibria computed at them, and write $G_k=G(x_k)$.
--
--   **Statement.**
--
--   1. **Bracketing.** For every unsampled price $\lambda$ with $\lambda_k<\lambda<\lambda_{k+1}$ and every equilibrium $x\in\mathrm{WE}(\lambda)$,
--   $$G_{k+1}\le G(x)\le G_k .$$
--   2. **Few coarse intervals.** For every $n\in\mathbb N$ and $\eta>0$,
--   $$\eta\cdot\#\bigl\{k<n:\ G_k-G_{k+1}>\eta\bigr\}\le G_0-G_n .$$
--
--   So linear or step interpolation of the sampled points is accurate to within $\eta$ on all but at most $(G_0-G_n)/\eta$ of the sample intervals. On those few intervals the curve can drop sharply, and refining the sampling there suffices. No assumption beyond monotonicity is needed. In particular the bound holds regardless of the possibly exponentially many breakpoints of the exact curve (Lemma 5.5).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 ("For each plot, we sample 101 prices"); monotonicity from Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Sampling the emission curve at finitely many prices** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: "For each plot, we
sample 101 prices λ"; justified by the monotonicity of Lemma 4.1, p. 25). Let `τ` have a convex
potential, let `g ≥ 0` be a constant single externality, let `0 ≤ λ_0 < λ_1 < λ_2 < …` be sampled
prices and `x_k ∈ WE(λ_k)` the computed equilibria, with total externality `G_k = G(x_k)`.
1. (bracketing) for every unsampled price `λ_k < λ < λ_{k+1}` and every `x ∈ WE(λ)`,
   `G_{k+1} ≤ G(x) ≤ G_k`;
2. (few coarse intervals) for every `η > 0`, the number of sample intervals `k < n` on which the
   curve drops by more than `η`, `G_k − G_{k+1} > η`, is at most `(G_0 − G_n)/η`. -/
theorem section_6_price_sampling (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (lam : ℕ → ℝ) (hlam0 : 0 ≤ lam 0) (hmono : StrictMono lam) (xs : ℕ → N.Flow)
    (hxs : ∀ k, xs k ∈ N.WE1 τ g0 (lam k)) :
    (∀ k (t : ℝ), lam k < t → t < lam (k + 1) → ∀ x ∈ N.WE1 τ g0 t,
      N.G1 g0 (xs (k + 1)) ≤ N.G1 g0 x ∧ N.G1 g0 x ≤ N.G1 g0 (xs k)) ∧
    ∀ (n : ℕ) (η : ℝ), 0 < η →
      η * ((Finset.range n).filter
        (fun k => η < N.G1 g0 (xs k) - N.G1 g0 (xs (k + 1)))).card ≤
        N.G1 g0 (xs 0) - N.G1 g0 (xs n) := by sorry

end CarbonPricingTraffic
