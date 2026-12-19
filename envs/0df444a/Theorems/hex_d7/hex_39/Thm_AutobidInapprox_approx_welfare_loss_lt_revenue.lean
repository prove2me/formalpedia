-- Prove2me | Theorems.hex_d7.hex_39.Thm_AutobidInapprox_approx_welfare_loss_lt_revenue
-- name    : AutobidInapprox.approx_welfare_loss_lt_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:31.315605+00:00
-- url     : https://prove2.me/theorems/d7395d6d-96c2-56c2-b3cf-c0e9a60da691
-- title:
--   Strict loss–revenue inequality for $\beta$-approximate equilibria
-- statement:
--   Let $I$ be a valid instance (nonnegative values, $M\ge1$) without reserve prices and with at least one autobidder. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $\beta<1$, and let $y$ be any allocation with every item fully allocated. If the revenue of $(m,x)$ is positive, then
--
--   $$
--   \mathrm{Wel}(y)-\mathrm{Wel}(x)\;<\;\mathrm{Rev}(m,x).
--   $$
--
--   The chain of inequalities in the proof of Proposition 2.6 (Section A.1) bounds the welfare an approximate equilibrium loses against any allocation by its revenue. This theorem shows that the bound is strict as soon as any payment is made.
--
--   Fix for each item a bidder of highest value, and let $B$ be the welfare that the other winners collect in $x$. The refined accounting gives $\mathrm{Wel}(y)-\mathrm{Wel}(x)\le\mathrm{Rev}(m,x)-B$. If $B=0$, each of those winners has value $0$. By the near-top condition with $\beta<1$, every bid on its item is then $0$, so their payments vanish and $\mathrm{Wel}(y)\le\mathrm{Wel}(x)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), proof of Proposition 2.6, Section A.1 (p. 26), applied to Definition 2.5 (p. 9)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Strict loss–revenue inequality for approximate equilibria** (strict form of the chain of
inequalities in the proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, applied to
Definition 2.5). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `β < 1` on a valid
instance without reserve prices and with at least one autobidder, and let `y` be any allocation. If
the revenue is positive, then `Wel(y) − Wel(x) < Rev(m, x)`. -/
theorem approx_welfare_loss_lt_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β < 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (hrevpos : 0 < I.revenue m x) :
    I.welfare y - I.welfare x < I.revenue m x := by
  sorry

end AutobidInapprox
