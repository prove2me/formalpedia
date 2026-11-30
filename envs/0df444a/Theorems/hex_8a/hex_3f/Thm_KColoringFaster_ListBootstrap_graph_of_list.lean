-- Prove2me | Theorems.hex_8a.hex_3f.Thm_KColoringFaster_ListBootstrap_graph_of_list
-- name    : KColoringFaster.ListBootstrap.graph_of_list
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:36:51.813333+00:00
-- url     : https://prove2.me/theorems/8a3f5f7f-a4da-4175-9145-36a5d817d2e4
-- title:
--   $k$-coloring reduces to $k$-list-coloring with the same running time and errors
-- statement:
--   This is the reduction of $k$-coloring to $k$-list-coloring used in Theorem 5.2: a graph $G$ on $n$ vertices is $k$-colorable exactly when the list instance $(G, L)$ with $L(v)=\{0,1,\dots,k-1\}$ for every vertex $v$ is list-colorable, and this instance has all lists of size $k$ and the same number $n$ of vertices.
--
--   Let $T:\mathbb N\to\mathbb R$ satisfy $T(n)\ge 1$ for all $n$, and let $\eta_Y,\eta_N:\mathbb N\to\mathbb R$ be error bounds. If $k$-list-coloring (all lists of size at most $k$, arbitrary palette) is decided by a randomized algorithm running in time $O^*(T(n))$ with error at most $\eta_Y(n)$ on colorable instances and at most $\eta_N(n)$ on non-colorable instances, then $k$-coloring of graphs is decided by a randomized algorithm running in time $O^*(T(n))$ with the same error bounds:
--
--   $$\mathrm{RandDecides}\big(\mathrm{encList},\,n,\,\mathrm{MaxListLE}\,k,\,\mathrm{ListColorable},\,T(n),\,\eta_Y,\,\eta_N\big)\ \Longrightarrow\ \mathrm{RandDecides}\big(\mathrm{encGraph},\,n,\,\mathrm{True},\,k\text{-colorable},\,T(n),\,\eta_Y,\,\eta_N\big).$$
--
--   This is what lets Theorem 5.2 state the $k$-coloring bound with the same $\varepsilon_k$ as the $k$-list-coloring bound.
--
--   **Formalization Note** The new algorithm writes the encoding of the list instance into memory in polynomial time and then runs the given list-coloring program through an interpreter, which costs a constant factor per simulated step; the hypothesis $T\ge 1$ absorbs the polynomial overhead into $O^*(T)$.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Theorem 5.2 (k-Coloring and List Coloring), p. 26: k-coloring is the special case of k-list-coloring with L(v) = [k].

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms

open Classical

namespace KColoringFaster.ListBootstrap

theorem graph_of_list (k : ℕ) (T : ℕ → ℝ) (ηY ηN : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (h : RandDecides encList ListInstance.n (MaxListLE k) ListColorable (fun I => T I.n) ηY ηN) :
    RandDecides encGraph GraphInstance.n (fun _ => True) (GraphInstance.KColorable k)
      (fun g => T g.n) ηY ηN := by sorry

end KColoringFaster.ListBootstrap
