-- Prove2me | Theorems.hex_a8.hex_1e.Thm_RobertsonSeymour1986_GM5_ExGrid_mesh_of_haven
-- name    : RobertsonSeymour1986.GM5.ExGrid.mesh_of_haven
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:27:59.862378+00:00
-- url     : https://prove2.me/theorems/a81ef1ac-2fa6-5470-a8ad-41e2c1688c80
-- title:
--   A haven yields a linked set with a path model on the other side
-- statement:
--   Let $G$ be a finite graph with a haven $\beta$ of order $K$, and let $h,k\ge1$ with $h+k\le K$. Then there is a vertex set $C$ with $|N(C)|=h$ such that
--
--   1. $X=N(C)$ is $k$-linked through $C$: for all $Y,Z\subseteq X$ with $|Y|=|Z|\le k$ there are $|Y|$ disjoint $Y$–$Z$ paths with all inner vertices in $C$;
--   2. there are disjoint vertex sets $M_0,\dots,M_{t-1}$, disjoint from $C$, each inducing a connected subgraph, with an edge between $M_i$ and $M_{i+1}$ for every $i$, each containing at most one vertex of $X$, and together covering $X$.
--
--   This is a variant of Lemma 4 of Diestel–Jensen–Gorbunov–Thomassen (a large-order haven replaces large tree-width, and a model of a path replaces their tree of maximum degree 3). It provides the highly connected set from which the grid is built.
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Lemma 4 (p. 5 of the preprint) and Lemma 5; havens as in Seymour-Thomas 1993.

import Mathlib
import Definitions.hex_54.hex_1c.Def_DvorakNorin2018_HavenCloudConfiguration
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem mesh_of_haven {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (K : ℕ)
    (β : Finset V → Finset V) (hβ : StableMSR.Recovery.Havens.Haven G K β) (h k : ℕ)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hK : h + k ≤ K) :
    ∃ (C : Finset V) (t : ℕ) (M : Fin t → Finset V),
      (nbhd G C).card = h ∧ XLinked G C (nbhd G C) k ∧
      (∀ i, (G.induce (M i : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i, Disjoint (M i) C) ∧
      (∀ i j : Fin t, i.val + 1 = j.val → ∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y) ∧
      (∀ i, (M i ∩ nbhd G C).card ≤ 1) ∧
      nbhd G C ⊆ Finset.univ.biUnion M := by sorry

end RobertsonSeymour1986.GM5.ExGrid
