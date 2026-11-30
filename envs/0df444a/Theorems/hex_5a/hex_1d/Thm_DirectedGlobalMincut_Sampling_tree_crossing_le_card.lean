-- Prove2me | Theorems.hex_5a.hex_1d.Thm_DirectedGlobalMincut_Sampling_tree_crossing_le_card
-- name    : DirectedGlobalMincut.Sampling.tree_crossing_le_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:15.694838+00:00
-- url     : https://prove2.me/theorems/5a1d5533-4db6-5042-9114-9fc61d967d88
-- title:
--   $|T\cap\delta^{in}(S)|\le|S|$, so $\Pr[X=1]=2-\mathbb E[X]$ on two-vertex rooted cuts
-- statement:
--   A spanning arborescence crosses a vertex set at most $|S|$ times; equality in the Markov step for two-vertex cuts.
--
--   Let $G$ be a directed graph with root $r$.
--
--   1. For every spanning $r$-arborescence $T$ and every vertex set $S$,
--   $$|T\cap\delta^{\mathrm{in}}(S)|\le|S| .$$
--   2. Let $(c_i,U_i)_{i\le k}$ be weights summing to $1$ on spanning $r$-arborescences, and let $S$ be a rooted cut with exactly two vertices. Then
--   $$\sum_ic_i\,\big[\,|U_i\cap\delta^{\mathrm{in}}(S)|=1\,\big]=2-\sum_{e\in\delta^{\mathrm{in}}(S)}\sum_ic_i\mathbf 1_{U_i}(e),$$
--   i.e. $\Pr[X=1]=2-\mathbb E[X]$ for the crossing number $X$.
--
--   Item 1 holds because an arborescence has at most one arc into each vertex. Together with $X\ge1$ for rooted cuts, it shows that the bound $\Pr[X=1]\ge2-\mathbb E[X]$ from the proof of Theorem 1.1 is an equality on every two-vertex cut, for any tree distribution. Item 2 does not require the weights to be nonnegative.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3 ('Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]'): the crossing number X = |T cap delta^-(S)| satisfies 1 <= X <= |S|, so the bound is an equality when |S| = 2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_crossing_le_card {n m : ℕ} (G : Graph n m) (r : Fin n) :
    (∀ T, IsTree G r T → ∀ S : Finset (Fin n), (T ∩ G.enteringArcs S).card ≤ S.card) ∧
    ∀ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), ∑ i, c i = 1 →
      (∀ i, IsTree G r (U i)) → ∀ S, IsRootedCut r S → S.card = 2 →
        ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) =
          2 - ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e := by sorry

end DirectedGlobalMincut.Sampling
