-- Prove2me | Theorems.hex_5b.hex_ac.Thm_AutobidInapprox_seq_concat
-- name    : AutobidInapprox.seq_concat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:57:56.634753+00:00
-- url     : https://prove2.me/theorems/5bac7d77-b7c9-5215-992a-6655bb013d36
-- title:
--   Concatenating second-price sequences preserves time-average RoS
-- statement:
--   Let $I$ be an instance of parallel second-price auctions, and let $(m_1^{(t)},x_1^{(t)})_{t=1}^{T_1}$ and $(m_2^{(t)},x_2^{(t)})_{t=1}^{T_2}$ be two second-price sequences, each satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Their concatenation is the sequence of length $T_1+T_2$ given by
--
--   $$
--   (m^{(t)},x^{(t)})=\begin{cases}(m_1^{(t)},x_1^{(t)}) & 1\le t\le T_1,\\ (m_2^{(t-T_1)},x_2^{(t-T_1)}) & T_1<t\le T_1+T_2.\end{cases}
--   $$
--
--   The concatenation again satisfies the $\beta$-approximate time-average RoS constraints. Its average revenue and average welfare are the length-weighted averages of those of the two pieces:
--
--   $$
--   \mathrm{Rev}(m,x)=\frac{T_1\,\mathrm{Rev}(m_1,x_1)+T_2\,\mathrm{Rev}(m_2,x_2)}{T_1+T_2},\qquad
--   \mathrm{Wel}(x)=\frac{T_1\,\mathrm{Wel}(x_1)+T_2\,\mathrm{Wel}(x_2)}{T_1+T_2}.
--   $$
--
--   Thus the time-average constraints of Definition 4.1 are stable under concatenation. Combined with repetition, the set of (revenue, welfare) values achievable by such sequences is closed under rational convex combinations.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), time-average RoS constraints and sequence objectives

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Concatenating second-price sequences** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19).
If `(m₁, x₁)` of length `T₁` and `(m₂, x₂)` of length `T₂` are second-price sequences satisfying
the `β`-approximate time-average RoS constraints, then so is their concatenation of length
`T₁ + T₂` (the rounds of the first followed by the rounds of the second), and its average revenue and
average welfare are the length-weighted averages of those of the two pieces. -/
theorem seq_concat {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T₁ T₂ : ℕ) (β : ℝ)
    (m₁ m₂ : ℕ → N → ℝ) (x₁ x₂ : ℕ → N → S → ℝ)
    (h₁ : I.IsSecondPriceSeq T₁ β m₁ x₁) (h₂ : I.IsSecondPriceSeq T₂ β m₂ x₂) :
    I.IsSecondPriceSeq (T₁ + T₂) β (fun t => if t ≤ T₁ then m₁ t else m₂ (t - T₁))
        (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) ∧
      I.seqRevenue (T₁ + T₂) (fun t => if t ≤ T₁ then m₁ t else m₂ (t - T₁))
          (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) =
        ((T₁ : ℝ) * I.seqRevenue T₁ m₁ x₁ + (T₂ : ℝ) * I.seqRevenue T₂ m₂ x₂) / ((T₁ + T₂ : ℕ) : ℝ) ∧
      I.seqWelfare (T₁ + T₂) (fun t => if t ≤ T₁ then x₁ t else x₂ (t - T₁)) =
        ((T₁ : ℝ) * I.seqWelfare T₁ x₁ + (T₂ : ℝ) * I.seqWelfare T₂ x₂) / ((T₁ + T₂ : ℕ) : ℝ) := by
  sorry

end AutobidInapprox
