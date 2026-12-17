-- Prove2me | Theorems.hex_91.hex_30.Thm_DownstreamSwap_minimax_step
-- name    : DownstreamSwap.minimax_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:25:09.643176+00:00
-- url     : https://prove2.me/theorems/9130b0b8-bae5-569a-a9e7-3a4e3a6326fb
-- title:
--   One-round minimax bound for weighted signed forecast losses
-- statement:
--   Let $P$ be a finite $\varepsilon$-net in a nonempty compact convex prediction space $C$. For each of finitely many objectives $j$, let its loss at forecast $x\in P$ and outcome $y\in C$ be $\ell_j(x,y)=s_j(x)(y-x)_{i_j(x)}$, where $s_j(x)$ is a sign. For all nonnegative weights there exists a probability vector $p$ on $P$ with
--   $$
--   \forall y\in C,\qquad \sum_{x\in P}p_x\sum_j w_j\ell_j(x,y)\le\varepsilon\sum_j w_j.
--   $$
--   The learner can choose this distribution before the adversary chooses its outcome. The inequality is the one-round oracle used by exponential weighting.
-- source:
--   Rivkin et al., https://arxiv.org/pdf/2606.29533v1, Section 3.4, p. 15, adversary-moves-first value at most epsilon; Lee et al., https://arxiv.org/abs/2108.03837, Appendix A.3, weighted minimax step for probabilistic learners.

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model

namespace DownstreamSwap

theorem minimax_step {d : ℕ} {C : Set (Fin d → ℝ)} (hc : Convex ℝ C) (hcomp : IsCompact C)
    (hC : C.Nonempty) (P : Finset (Fin d → ℝ)) {ε : ℝ} (hn : IsLinftyNet C P ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : J → P → Fin d) (s : J → P → Bool) :
    ∃ p ∈ stdSimplex ℝ P, ∀ y ∈ C,
      (∑ x : P, p x * ∑ j, w j * ((if s j x then (1:ℝ) else -1) *
        (y (i j x) - x.val (i j x)))) ≤ ε * ∑ j, w j := by sorry

end DownstreamSwap
