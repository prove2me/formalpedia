-- Prove2me | Theorems.hex_72.hex_60.Thm_DirectedGlobalMincut_Sampling_rooted_cut_average_bound
-- name    : DirectedGlobalMincut.Sampling.rooted_cut_average_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:06:36.944386+00:00
-- url     : https://prove2.me/theorems/7260b77b-0c4c-5c85-aa9c-62434399dcb2
-- title:
--   Rooted minimum cut $\lambda$ satisfies $\lambda(n-1)\le w(E)$
-- statement:
--   The rooted minimum cut is at most the average in-weight.
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$ and nonnegative real arc weights $w$. If every rooted cut (nonempty $S$, $r\notin S$) has weight at least $\lambda$, then
--   $$\lambda\,(n-1)\ \le\ w(E)=\sum_ew_e .$$
--
--   So the rooted minimum cut value $\lambda$ is at most $w(E)/(n-1)$. This matches the packing picture behind the proof of Theorem 1.1: $\lambda$ arc-disjoint arborescences (counted with multiplicity), each with $n-1$ arcs, fit into total weight $w(E)$. Equivalently, the vector $q=w/L$ with $L\le\lambda$ has total mass at least $n-1$, the mass of any point of $\mathcal A_r$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: rooted minimum cut value lambda and q = w/L; averaging bound lambda (n-1) <= w(E) from the n-1 disjoint singleton in-cuts (consistent with the packing of lambda arborescences of n-1 arcs each); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem rooted_cut_average_bound {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) :
    lam * ((n : ℝ) - 1) ≤ ∑ e, w e := by sorry

end DirectedGlobalMincut.Sampling
