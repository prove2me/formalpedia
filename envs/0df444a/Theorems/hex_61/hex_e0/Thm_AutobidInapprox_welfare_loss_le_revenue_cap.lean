-- Prove2me | Theorems.hex_61.hex_e0.Thm_AutobidInapprox_welfare_loss_le_revenue_cap
-- name    : AutobidInapprox.welfare_loss_le_revenue_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:43:47.865575+00:00
-- url     : https://prove2.me/theorems/61e00e41-534d-5917-8ab0-d4b5ecdfbb5b
-- title:
--   Welfare loss at most $(1-1/M)$ times revenue
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, no reserve prices, and multiplier cap $M$. Every autobidding equilibrium $(m,x)$ (Definition 2.1) satisfies
--
--   $$
--   M\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\mathrm{Wel}(x)\Bigr)\;\le\;(M-1)\cdot\mathrm{Rev}(m,x).
--   $$
--
--   In words, the welfare lost at equilibrium is at most a $(1-1/M)$ fraction of the revenue collected. This sharpens the bound "welfare loss $\le$ revenue" implicit in the proof of Proposition 2.6. For $M=1$ every equilibrium is optimal. Since $\mathrm{Rev}(m,x)\le\mathrm{Wel}(x)$ by the RoS constraints, the bound implies the cap-dependent price-of-anarchy bound $\mathrm{OPT}\le(2-1/M)\,\mathrm{Wel}(x)$.
--
--   The bound is attained. The instance with values $v=\begin{pmatrix}1/M&1-1/M\\1&0\end{pmatrix}$ has an equilibrium with welfare loss $1-1/M$ and revenue $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare loss is at most a `(1 − 1/M)` fraction of the revenue** (cap-dependent form of the
argument of Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). On an instance with
nonnegative values, no reserve prices and at least one autobidder, every autobidding equilibrium
`(m, x)` satisfies `M · (sup_{x*} Wel(x*) − Wel(x)) ≤ (M − 1) · Rev(m, x)`. -/
theorem welfare_loss_le_revenue_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * (I.optAllocWelfare - I.welfare x) ≤ (I.M - 1) * I.revenue m x := by
  sorry

end AutobidInapprox
