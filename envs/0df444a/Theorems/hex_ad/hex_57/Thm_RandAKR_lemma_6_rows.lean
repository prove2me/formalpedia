-- Prove2me | Theorems.hex_ad.hex_57.Thm_RandAKR_lemma_6_rows
-- name    : RandAKR.lemma_6_rows
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:23:36.161745+00:00
-- url     : https://prove2.me/theorems/ad57f188-12ef-5452-8c3d-aa4b6086baf9
-- title:
--   Lemma 6 — swap bound $k(s-d-1)\le24td$ (rows of a bipartite graph)
-- statement:
--   Let $g$ be an increasing $\{0,1\}$-valued function of sets of cells of a finite matrix with row set $U$ and column set $V$, and consider a restriction of $g$ in which a set of cells is free and all other cells are fixed. Suppose the restricted function has randomized query complexity $R_{1/3}\le t$.
--
--   Let $S\subseteq U$ be a set of $s\ge2$ rows that is *interchangeable*: every permutation of $S$ fixing the other rows preserves the set of free cells and the restricted function. Let $P$ be a minterm of the restriction, on either sign ($g$ or its dual). Suppose exactly $k$ rows of $S$ contain a cell of $P$ and every column contains at most $d$ cells of $P$ in rows of $S$. Then
--   $$k\,(s-d-1)\ \le\ 24\,t\,d .$$
--
--   This is the form of the swap bound used for bipartite properties. Exchanging the roles of rows and columns gives the same bound for interchangeable columns.
--
--   **Formalization Note** The inequality is stated over the reals, so it is trivially true when $s\le d+1$.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 5, Lemma 6, the case of free rows of a bipartite restriction

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem lemma_6_rows {U V : Type} [Fintype U] [Fintype V] (g : Set (U × V) → Bool)
    (hmono : Monotone g) (ρ : Restriction (Set (U × V))) (t : ℕ)
    (ht : R (restrictFn g ρ.free ρ.fixed) ≤ t)
    (S : Finset U) (hS : 2 ≤ S.card) (hinter : RowsInterchangeable g ρ S)
    (s : Bool) (P : Set (U × V)) (hP : ρ.IsMinterm g s P)
    (d : ℕ) (hd : ∀ v : V, {u | u ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by sorry
end RandAKR
