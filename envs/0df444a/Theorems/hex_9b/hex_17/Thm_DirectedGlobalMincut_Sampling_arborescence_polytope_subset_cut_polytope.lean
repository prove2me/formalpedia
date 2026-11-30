-- Prove2me | Theorems.hex_9b.hex_17.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_subset_cut_polytope
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_subset_cut_polytope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:01:25.361947+00:00
-- url     : https://prove2.me/theorems/9b176e5f-ecf7-521c-a08e-974d4fc3db3e
-- title:
--   $\mathcal A_r$ is contained in the cut polytope $P_T$ of Lemma 3.1, for every $T$
-- statement:
--   The arborescence polytope is contained in the cut polytope of Lemma 3.1.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and let $T$ be a spanning $r$-arborescence. Every point $x$ of the arborescence polytope $\mathcal A_r=\operatorname{conv}\{\mathbf 1_R: R\text{ a spanning } r\text{-arborescence}\}$ satisfies
--
--   1. $x\ge0$;
--   2. $x(E)=n-1$;
--   3. $(\mathbf 1_T+x)(\delta^-(S))\ge2$ for every rooted cut $S$ (nonempty $S\subseteq V\setminus\{r\}$).
--
--   In other words $\mathcal A_r\subseteq P_T$, where $P_T$ is the polytope of fractional solutions to Lemma 3.1 (b)–(c), and this holds for every choice of $T$. The inclusion is strict in general: $P_T$ is the convex hull of the swap structures of $T$ (`cut_polytope_swap_hull`), and a swap structure need not be an arborescence (`swap_structure_not_arborescence`). This is why the max-flow call of Lemma 3.1 can succeed even when $q$ dominates no point of $\mathcal A_r$ (`feasible_flow_without_domination`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c), p. 3, and the definition of A_r, p. 2: every point of the arborescence polytope satisfies the fractional Lemma 3.1 conditions (b)-(c) relative to any spanning arborescence T; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_subset_cut_polytope {n m : ℕ} (G : Graph n m) (r : Fin n)
    (T : Finset (Fin m)) (hT : IsTree G r T) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) :
    (∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + x e) S := by sorry

end DirectedGlobalMincut.Sampling
