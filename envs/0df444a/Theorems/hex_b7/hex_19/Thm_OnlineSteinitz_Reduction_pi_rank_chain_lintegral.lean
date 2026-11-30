-- Prove2me | Theorems.hex_b7.hex_19.Thm_OnlineSteinitz_Reduction_pi_rank_chain_lintegral
-- name    : OnlineSteinitz.Reduction.pi_rank_chain_lintegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:39.034375+00:00
-- url     : https://prove2.me/theorems/b71932a9-c94b-5dbd-b4f9-eb66da7fb00e
-- title:
--   Peeling exponential factors from a product of independent tapes
-- statement:
--   Let $(\Omega_i,\mu_i)_{i\in\iota}$ be finitely many probability spaces (all equal to $\Omega$) and $\mathbb P=\bigotimes_i\mu_i$. Let $\rho:\iota\to\mathbb N$ be a rank and $S\subseteq\iota$ finite. Suppose $H\ge 0$ is measurable and does not depend on the coordinates in $S$, and for each $u\in S$ a measurable $g_u\ge 0$ depends only on the coordinate $u$ and the coordinates of strictly larger rank, with
--   $$\int g_u(\omega\text{ with }\omega_u:=t)\,d\mu_u(t)\le c_u\quad\text{for every }\omega.$$
--   Then
--   $$\int H\prod_{u\in S}g_u\,d\mathbb P\le\Big(\prod_{u\in S}c_u\Big)\int H\,d\mathbb P .$$
--
--   With rank equal to node capacity, this is the "average over the deepest tape, then move to its parent" argument in the proof of Lemma 2.4 and the conditioning step of Theorem 2.1 (i), stated with nonnegative extended-real integrals.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, proof of Lemma 2.4 (pp.10–11, Figure 3) and proof of Theorem 2.1 (i) (p.10)

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem pi_rank_chain_lintegral {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (ρ : ι → ℕ) (S : Finset ι)
    (H : (ι → Ω) → ENNReal) (g : ι → (ι → Ω) → ENNReal) (c : ι → ENNReal)
    (hH : Measurable H) (hHdep : ∀ η η' : ι → Ω, (∀ x, x ∉ S → η x = η' x) → H η = H η')
    (hmeas : ∀ u ∈ S, Measurable (g u))
    (hdep : ∀ u ∈ S, ∀ η η' : ι → Ω, (∀ x, (x = u ∨ ρ u < ρ x) → η x = η' x) → g u η = g u η')
    (hbound : ∀ u ∈ S, ∀ η : ι → Ω, ∫⁻ t, g u (Function.update η u t) ∂(μ u) ≤ c u) :
    ∫⁻ η, H η * ∏ u ∈ S, g u η ∂(Measure.pi μ) ≤ (∏ u ∈ S, c u) * ∫⁻ η, H η ∂(Measure.pi μ) := by sorry

end OnlineSteinitz.Reduction
