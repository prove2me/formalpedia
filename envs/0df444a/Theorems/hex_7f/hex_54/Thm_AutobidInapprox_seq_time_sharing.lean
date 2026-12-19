-- Prove2me | Theorems.hex_7f.hex_54.Thm_AutobidInapprox_seq_time_sharing
-- name    : AutobidInapprox.seq_time_sharing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:55.32252+00:00
-- url     : https://prove2.me/theorems/7f54d4e2-426c-5cc7-928b-b73dd48cbce3
-- title:
--   Time-sharing between two equilibria is a second-price sequence
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices and with a nonempty set $N$ of autobidders. Let $(m^1,x^1)$ and $(m^2,x^2)$ be autobidding equilibria (Definition 2.1), and let $a,b\ge1$ be integers. Consider the sequence of length $a+b$ that plays $(m^1,x^1)$ in rounds $1,\dots,a$ and $(m^2,x^2)$ in rounds $a+1,\dots,a+b$. It is a second-price sequence satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1), and
--
--   $$
--   \mathrm{Rev}=\frac{a\,\mathrm{Rev}(m^1,x^1)+b\,\mathrm{Rev}(m^2,x^2)}{a+b},\qquad
--   \mathrm{Wel}=\frac{a\,\mathrm{Wel}(x^1)+b\,\mathrm{Wel}(x^2)}{a+b}.
--   $$
--
--   Thus every rational convex combination of the (revenue, welfare) pairs of two equilibria is achieved by a second-price sequence. This extends the observation in the proof of Theorem 4.5 that a single equilibrium is a second-price sequence.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19); proof of Theorem 4.5 (p. 33: an autobidding equilibrium satisfies the preconditions of Definition 4.1)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Time-sharing between equilibria** (Definition 4.1 and the proof of Theorem 4.5,
arXiv:2602.09110v1, pp. 18-20, 33). On an instance without reserve prices and with at least one
autobidder, let `(m₁, x₁)` and `(m₂, x₂)` be autobidding equilibria and `a, b ≥ 1`. Playing
`(m₁, x₁)` for `a` rounds and then `(m₂, x₂)` for `b` rounds is a second-price sequence of length
`a + b` satisfying the exact (`β = 0`) time-average RoS constraints, whose average revenue and average
welfare are the `a : b` weighted averages of the revenues and welfares of the two equilibria. -/
theorem seq_time_sharing {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (m₁ m₂ : N → ℝ) (x₁ x₂ : N → S → ℝ)
    (h₁ : I.IsEquilibrium m₁ x₁) (h₂ : I.IsEquilibrium m₂ x₂) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ m x, I.IsSecondPriceSeq (a + b) 0 m x ∧
      I.seqRevenue (a + b) m x = ((a : ℝ) * I.revenue m₁ x₁ + (b : ℝ) * I.revenue m₂ x₂) / (a + b) ∧
      I.seqWelfare (a + b) x = ((a : ℝ) * I.welfare x₁ + (b : ℝ) * I.welfare x₂) / (a + b) := by
  sorry

end AutobidInapprox
