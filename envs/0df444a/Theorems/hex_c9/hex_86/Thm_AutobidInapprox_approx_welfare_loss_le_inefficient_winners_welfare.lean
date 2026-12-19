-- Prove2me | Theorems.hex_c9.hex_86.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_welfare
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:08:25.703702+00:00
-- url     : https://prove2.me/theorems/c986258e-23aa-5eae-91e3-194a0159f849
-- title:
--   Approximate equilibria: $(1-\beta)$ times the welfare loss is at most the inefficient winners' welfare
-- statement:
--   This extends the inefficient-winner refinement of Proposition 2.6 to the approximate autobidding equilibria of Definition 2.5.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta\le1$. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   (1-\beta)\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;\sum_{i\in W}\ \sum_{j\in S}x_{ij}\,v_{ij}.
--   $$
--
--   For $\beta=0$ this is the exact-equilibrium statement. For $\beta<1$ it gives
--
--   $$
--   \mathrm{OPT}\le\mathrm{Wel}(x)+\frac{1}{1-\beta}\,\mathrm{Wel}_W(x),
--   $$
--
--   which refines the approximate price-of-anarchy bound $\mathrm{OPT}\le\frac{2-\beta}{1-\beta}\mathrm{Wel}(x)$ by charging only the inefficient winners.
--
--   **Formalization Note** Definition 2.5 is `IsApproxEquilibrium β`. Its RoS item reads $(1-\beta)\sum_j x_{ij}p_{ij}\le\sum_j x_{ij}v_{ij}$, with $p_{ij}$ the highest competing bid.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **For approximate equilibria, welfare loss is at most the welfare of the inefficient winners,
up to the factor `1 - β`** (Definition 2.5, arXiv:2602.09110v1, p. 9, with the proof of
Proposition 2.6 in Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium
with `β ≤ 1` on an instance with nonnegative values. Call `i` an *inefficient winner* if `x_{ij} > 0`
for some item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`(1 - β) (sup_{x*} Wel(x*) - Wel(x))` is at most the total welfare `Σ_j x_{ij} v_{ij}` of the
inefficient winners. -/
theorem approx_welfare_loss_le_inefficient_winners_welfare {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) :
    (1 - β) * (I.optAllocWelfare - I.welfare x) ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
