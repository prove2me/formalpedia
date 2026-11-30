-- Prove2me | Theorems.hex_68.hex_5a.Thm_DirectedGlobalMincut_Sampling_binary_search_guess
-- name    : DirectedGlobalMincut.Sampling.binary_search_guess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:23:57.768218+00:00
-- url     : https://prove2.me/theorems/685ada47-0d26-500b-bbbd-e478ff338cea
-- title:
--   Footnote 1: binary search for the guess $L$ with $L\le\lambda<4L/3$
-- statement:
--   Footnote 1 of the paper: the approximation step can be replaced by a binary search for the guess $L$.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative edge weights $w$, and let $\lambda\ge1$ be the minimum weight of a rooted cut, i.e. $w(\delta^-(S))\ge\lambda$ for every rooted cut $S$ (nonempty, $r\notin S$), with equality for some rooted cut. For $L>0$ put $q_L(e)=w_e/L$. Then:
--
--   1. **The feasibility test is monotone.** For every $L>0$,
--   $$q_L \text{ dominates some point of } \mathcal A_r \iff L\le\lambda .$$
--   2. **The threshold of the geometric search.** There is an index $j\ge0$ such that $q_{(5/4)^j}$ dominates a point of $\mathcal A_r$ while $q_{(5/4)^{j+1}}$ does not, and $L=(5/4)^j$ satisfies
--   $$L\le\lambda<\tfrac43L .$$
--
--   Part 1 is the predicate tested by the binary search: the guess $L$ is feasible exactly when it does not exceed $\lambda$. Part 2 shows that the largest feasible guess on the grid $\{(5/4)^j\}$ satisfies the condition $L\le\lambda<4L/3$, which is all the proof of Theorem 1.1 uses about $L$. Hence the sampling procedure works with $L$ found by binary search instead of from Quanrud's approximation algorithm.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, p. 3, footnote 1 ('We can avoid calling Quanrud's algorithm by using standard binary search to find C such that lambda <= C <= 5 lambda/4') together with the choice q(e) = w_e/L and the condition L <= lambda < 4L/3 in the proof of Theorem 1.1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem binary_search_guess {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam) :
    (∀ L : ℝ, 0 < L → (Dominates G r (fun e => w e / L) ↔ L ≤ lam)) ∧
    ∃ j : ℕ, Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ j) ∧
      ¬ Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ (j + 1)) ∧
      (5 / 4 : ℝ) ^ j ≤ lam ∧ lam < 4 / 3 * (5 / 4 : ℝ) ^ j := by sorry

end DirectedGlobalMincut.Sampling
