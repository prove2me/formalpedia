-- Prove2me | Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq
-- name    : AutobidInapprox.welfare_loss_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:11:18.32484+00:00
-- url     : https://prove2.me/theorems/98fd991b-03c1-5033-b9e1-556fafd7540e
-- title:
--   Welfare loss equals total shortfall below top values
-- statement:
--   Let $I$ be an instance with at least one autobidder, and write $\bar v_j=\max_{i'}v_{i'j}$ for the top value of item $j$. For every allocation $x$, meaning $0\le x_{ij}\le1$ and $\sum_ix_{ij}=1$ for every item $j$,
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)-\mathrm{Wel}(x)\;=\;\sum_{j}\sum_{i}x_{ij}\,\bigl(\bar v_j-v_{ij}\bigr).
--   $$
--
--   The welfare lost by an allocation is exactly the total shortfall of its winners' values below the top value of each item. This is the basic accounting identity behind the proof of Proposition 2.6. There, the shortfall of a winner who outbids the top-value bidder is bounded by its payment, which in turn is bounded through the RoS constraints. In particular, $x$ is welfare-optimal if and only if every item is shared only among autobidders attaining its top value.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), benchmark sup LWel(x*) of Section 2 (p. 7), per-item accounting in the proof of Proposition 2.6 (Section A.1, p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Exact formula for the welfare loss of an allocation** (the per-item accounting in the proof of
Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, with the benchmark `sup_{x*} LWel(x*)` of
Section 2, p. 7). On any instance with at least one autobidder, every allocation `x` (entries in
`[0, 1]`, every item fully allocated) loses exactly
`sup_{x*} Wel(x*) − Wel(x) = Σ_j Σ_i x_{ij} (max_{i'} v_{i'j} − v_{ij})`: the welfare loss is the total
shortfall of the winners' values below the top value of each item. -/
theorem welfare_loss_eq {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (x : N → S → ℝ) (hx : IsAllocation x) :
    I.optAllocWelfare - I.welfare x =
      ∑ j, ∑ i, x i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j) := by
  sorry

end AutobidInapprox
