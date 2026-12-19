-- Prove2me | Theorems.hex_d3.hex_d3.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_cap
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:22:04.367634+00:00
-- url     : https://prove2.me/theorems/d3d33e3d-62e8-5c2c-882e-36c095500aa6
-- title:
--   Approximate equilibria: $(1-\beta)M(\mathrm{OPT}-\mathrm{Wel})\le(M-1+\beta)\,\mathrm{Wel}_W$
-- statement:
--   This extends the cap-dependent inefficient-winner refinement of Proposition 2.6 to the approximate autobidding equilibria of Definition 2.5.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $0\le\beta\le1$. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   (1-\beta)\,M\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;\bigl(M-(1-\beta)\bigr)\sum_{i\in W}\sum_{j\in S}x_{ij}v_{ij}.
--   $$
--
--   For $\beta=0$ this is the exact bound $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)\mathrm{Wel}_W$. Taking $W=N$ recovers the approximate price-of-anarchy bound with the factor $\frac{(2-\beta)M-(1-\beta)}{(1-\beta)M}$.
--
--   **Formalization Note** Definition 2.5 is `IsApproxEquilibrium β`. Winners bid at least a $(1-\beta)$ fraction of every bid, and the approximate RoS condition reads $(1-\beta)\sum_jx_{ij}p_{ij}\le\sum_jx_{ij}v_{ij}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Cap-dependent inefficient-winner bound for approximate equilibria** (Definition 2.5,
arXiv:2602.09110v1, p. 9, with the proof of Proposition 2.6 in Section A.1, p. 26). Let `(m, x)` be
a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on an instance with nonnegative values and
cap `M`. Call `i` an *inefficient winner* if `x_{ij} > 0` for some item `j` with
`v_{ij} < max_{i'} v_{i'j}`. Then
`(1 - β) M (sup_{x*} Wel(x*) - Wel(x)) ≤ (M - (1 - β)) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem approx_welfare_loss_le_inefficient_winners_cap {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) :
    (1 - β) * I.M * (I.optAllocWelfare - I.welfare x) ≤
      (I.M - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
