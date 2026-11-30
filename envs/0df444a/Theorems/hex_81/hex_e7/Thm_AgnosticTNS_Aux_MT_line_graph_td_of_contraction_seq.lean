-- Prove2me | Theorems.hex_81.hex_e7.Thm_AgnosticTNS_Aux_MT_line_graph_td_of_contraction_seq
-- name    : AgnosticTNS.Aux.MT.line_graph_td_of_contraction_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:23.87512+00:00
-- url     : https://prove2.me/theorems/81e73211-020a-5e8d-84cf-2772776c3e02
-- title:
--   Contraction sequence of complexity $C$ gives a tree decomposition of $L(G)$ of width $\le 2C$ (Lemma 5.11)
-- statement:
--   This is the second inequality of (5.26) in Lemma 5.11 of Caro–McHugh–Strelchuk, $\operatorname{tw}(L(G))\le 2\operatorname{cc}(G)$, in constructive form. It is the converse of the Markov–Shi construction [MS08, Proposition 4.2].
--
--   Let $G=([n],E)$ be a connected simple graph and let $L(G)$ be its line graph: one vertex per edge of $G$, two edges adjacent when they share an endpoint. Let $\sigma$ be a contraction sequence of $G$ (Definition 5.4) of complexity $C$. That is, every vertex created by a merge of parts $A,B$ has degree $|\operatorname{cut}_G(A\cup B)|\le C$.
--
--   Then $L(G)$ has a tree decomposition in which every bag has at most $2C+1$ elements. Concretely, there are a finite tree $\mathcal T$ and bags $B_s\subseteq E$ such that:
--
--   1. every edge of $G$ lies in some bag;
--   2. any two edges of $G$ sharing an endpoint lie together in some bag;
--   3. for every edge $e$, the nodes whose bags contain $e$ induce a connected subtree of $\mathcal T$;
--   4. $|B_s|\le 2C+1$ for every node $s$.
--
--   Hence $\operatorname{tw}(L(G))\le 2C$, and minimising over $\sigma$ gives $\operatorname{tw}(L(G))\le 2\operatorname{cc}(G)$.
--
--   The decomposition is the merge tree of $\sigma$. A leaf for vertex $v$ carries the edges at $v$, and the node of a merge of $A$ and $B$ carries $\operatorname{cut}(A)\cup\operatorname{cut}(B)$. Its size is $|\operatorname{cut}(A\cup B)|$ plus the number $m$ of $A$–$B$ edges, the quantity (5.28) of the paper.
--
--   **Formalization Note** Contraction sequences and their complexity are the platform definitions `AgnosticTNS.Supplement.IsContractionSeq` and `contrComplexity`. Edges are elements of `Sym2 (Fin n)` in `G.edgeFinset`; condition 2 is stated for all pairs, including equal edges. Connectivity of a subtree is connectivity of the induced subgraph of $\mathcal T$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11, second inequality of (5.26) (tw(L(G)) ≤ 2cc(G)) and its proof, Eq. (5.28), pp.44-45; Markov–Shi [MS08, Proposition 4.2]

import Mathlib
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.MT

theorem line_graph_td_of_contraction_seq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (steps : List (Finset (Fin n) × Finset (Fin n))) (hs : IsContractionSeq G steps) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ 2 * contrComplexity G steps + 1) := by sorry

end AgnosticTNS.Aux.MT
