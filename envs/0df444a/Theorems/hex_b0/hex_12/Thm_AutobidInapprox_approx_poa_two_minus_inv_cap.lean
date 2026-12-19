-- Prove2me | Theorems.hex_b0.hex_12.Thm_AutobidInapprox_approx_poa_two_minus_inv_cap
-- name    : AutobidInapprox.approx_poa_two_minus_inv_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:21:52.742074+00:00
-- url     : https://prove2.me/theorems/b012f7f7-b152-5997-b64f-8f306c8cc5df
-- title:
--   Approximate equilibria: PoA at most $\frac{2-\beta}{1-\beta}-\frac1M$ under cap $M$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and multiplier cap $M\ge1$. Let $0\le\beta\le1$ and let $(m,x)$ be a $\beta$-approximate autobidding equilibrium in the sense of Definition 2.5. Then every allocation $y$ satisfies
--
--   $$
--   (1-\beta)\,M\cdot\mathrm{Wel}(y)\;\le\;\bigl((2-\beta)M-(1-\beta)\bigr)\cdot\mathrm{Wel}(x).
--   $$
--
--   The right-hand coefficient interpolates between the two known bounds. For $\beta=0$ it gives $\mathrm{OPT}\le(2-1/M)\,\mathrm{Wel}(x)$ for exact equilibria. For $M=1$ it gives $(1-\beta)\,\mathrm{Wel}(y)\le\mathrm{Wel}(x)$. As $M\to\infty$ it tends to the cap-free bound $(1-\beta)\,\mathrm{Wel}(y)\le(2-\beta)\,\mathrm{Wel}(x)$ obtained from Proposition 2.6 under Definition 2.5. For every finite cap $M$, the approximate price of anarchy is therefore at most
--
--   $$
--   \frac{(2-\beta)M-(1-\beta)}{(1-\beta)M}=\frac{2-\beta}{1-\beta}-\frac1M .
--   $$
--
--   **Formalization Note** Definition 2.5 is `Instance.IsApproxEquilibrium β`. It requires near-top winners, $(1-\beta)\,m_{i'}v_{i'j}\le m_iv_{ij}$ whenever $x_{ij}>0$; full allocation; approximate RoS; and approximate pacing. An allocation $y$ is a fractional assignment with $\sum_iy_{ij}=1$ for every item. Reserve prices play no role in Definition 2.5.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and Proposition 2.6 (p. 9), proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Cap-dependent price of anarchy for approximate equilibria** (Definition 2.5 and the argument of
Proposition 2.6, arXiv:2602.09110v1, pp. 8-9 and Section A.1, p. 26). Let `(m, x)` be a
`β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a valid instance with at least one
autobidder and multiplier cap `M`, and let `y` be any allocation. Then
`(1 − β) · M · Wel(y) ≤ ((2 − β) · M − (1 − β)) · Wel(x)`. For `β = 0` this is
`OPT ≤ (2 − 1/M) · Wel(x)`; for `M = 1` it is `(1 − β) · Wel(y) ≤ Wel(x)`. -/
theorem approx_poa_two_minus_inv_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    (1 - β) * I.M * I.welfare y ≤ ((2 - β) * I.M - (1 - β)) * I.welfare x := by
  sorry

end AutobidInapprox
