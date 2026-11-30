-- Prove2me | Theorems.hex_70.hex_b4.Thm_DirectedGlobalMincut_Sampling_exact_arborescence_decomposition
-- name    : DirectedGlobalMincut.Sampling.exact_arborescence_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:50.300797+00:00
-- url     : https://prove2.me/theorems/70b48cd5-07f7-44b3-ac01-a8c07824e4b4
-- title:
--   Total multiplicity $k(n-1)$ and rooted cuts $\ge k$: the multigraph is exactly $k$ arborescences
-- statement:
--   A tight multigraph splits exactly into arborescences.
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$, and let $w$ assign a nonnegative integer multiplicity to every arc. Suppose that
--
--   1. the total multiplicity is $\sum_ew_e=k(n-1)$, and
--   2. every rooted cut has weight at least $k$: $w(\delta^{\mathrm{in}}(S))\ge k$ for every nonempty $S$ with $r\notin S$.
--
--   Then the multigraph with multiplicities $w$ is exactly the union of $k$ spanning $r$-arborescences $A_1,\dots,A_k$:
--   $$\#\{s:\ e\in A_s\}=w_e\quad\text{for every arc } e .$$
--
--   Section 3 of the source uses the case $k=2$. The multigraph $G'$ with multiplicities $\mathbf 1_T+f$ has $2(n-1)$ edges by Lemma 3.1(b) and rooted connectivity $2$ by Lemma 3.1(c), so the two arborescences of Theorem 3.2 partition it. Lemma 2.2 then follows by choosing one of them uniformly at random.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 3, deduction of Lemma 2.2 from Lemma 3.1, p. 4: 'G' contains two edge-disjoint r-arborescences. Since Lemma 3.1(b) implies that G' is a graph on n vertices with 2(n-1) edges, these two arborescences partition G''; generalized from 2 to k arborescences; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem exact_arborescence_decomposition {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hsum : ∑ e, w e = k * (n - 1))
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card = w e := by sorry

end DirectedGlobalMincut.Sampling
