-- Prove2me | Theorems.hex_65.hex_ca.Thm_RandAKR_lemma_6
-- name    : RandAKR.lemma_6
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:19:57.286557+00:00
-- url     : https://prove2.me/theorems/65ca6723-9c6e-5a7d-a566-0d3746e7cf8f
-- title:
--   Lemma 6 — swap bound $k(s-d-1)\le24td$ (graphs)
-- statement:
--   Let $f$ be an increasing $\{0,1\}$-valued function of graphs on a finite vertex set $V$, and consider a restriction of $f$ in which a set of pairs is free and all other pairs are fixed. Suppose the restricted function has randomized query complexity $R_{1/3}\le t$.
--
--   Let $S\subseteq V$ be a set of $s\ge2$ vertices that is *interchangeable*: every permutation of $S$ fixing the other vertices preserves the set of free pairs and the restricted function. Let $P$ be a minterm of the restriction, on either sign ($f$ or its dual). Suppose exactly $k$ vertices of $S$ are nonisolated in $P$ and every vertex of $V$ has at most $d$ neighbours in $S$ in $P$. Then
--   $$k\,(s-d-1)\ \le\ 24\,t\,d .$$
--
--   If $d$ is small compared with $s$, then $k=O(td/s)$, so a low-degree minterm leaves most of $S$ isolated. This is the only place where the query algorithm is analysed beyond certificate size.
--
--   **Formalization Note** The inequality is stated over the reals, so it is trivially true when $s\le d+1$.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 5, Lemma 6

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem lemma_6 {V : Type} [Fintype V] (f : SimpleGraph V → Bool) (hmono : Monotone f)
    (ρ : Restriction (SimpleGraph V)) (t : ℕ) (ht : R (graphRestrictFn f ρ) ≤ t)
    (S : Finset V) (hS : 2 ≤ S.card) (hinter : Interchangeable f ρ S)
    (s : Bool) (P : SimpleGraph V) (hP : ρ.IsMinterm f s P)
    (d : ℕ) (hd : ∀ v : V, {u | u ∈ S ∧ P.Adj v u}.ncard ≤ d) :
    ({v | v ∈ S ∧ ∃ u, P.Adj v u}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by sorry
end RandAKR
