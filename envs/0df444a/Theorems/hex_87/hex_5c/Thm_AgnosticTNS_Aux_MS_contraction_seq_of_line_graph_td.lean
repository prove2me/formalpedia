-- Prove2me | Theorems.hex_87.hex_5c.Thm_AgnosticTNS_Aux_MS_contraction_seq_of_line_graph_td
-- name    : AgnosticTNS.Aux.MS.contraction_seq_of_line_graph_td
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:16:48.979581+00:00
-- url     : https://prove2.me/theorems/875cd70d-7a1f-537a-b203-5d8a50e84862
-- title:
--   A tree decomposition of $L(G)$ of width $k$ gives a contraction sequence of complexity $\le k$ (Lemma 5.11, Markov–Shi)
-- statement:
--   This is the constructive direction of the Markov–Shi identity used in Lemma 5.11 of Caro–McHugh–Strelchuk: "Given a tree decomposition of $L(G)$ of width $k$, a contraction sequence of complexity at most $k$ can be constructed". It is stated for the merge convention of Definition 5.4, in which loops are deleted as soon as they appear.
--
--   Let $G=([n],E)$ be a finite simple graph and let $L(G)$ be its line graph: one vertex per edge of $G$, two edges adjacent when they share an endpoint. Let $(\mathcal T,(B_s)_s)$ be a tree decomposition of $L(G)$ of width at most $k$. That is, $\mathcal T$ is a finite tree and every bag $B_s\subseteq E$ has $|B_s|\le k+1$, with:
--
--   1. every edge of $G$ lies in some bag;
--   2. any two edges of $G$ sharing an endpoint lie together in some bag;
--   3. for every edge $e$, the nodes $s$ with $e\in B_s$ induce a connected subtree of $\mathcal T$.
--
--   Then $G$ has a contraction sequence (Definition 5.4) whose complexity is at most $k$. Every vertex created by a contraction, representing a merged vertex set $S$, satisfies
--   $$
--   |\operatorname{cut}_G(S)|\le k .
--   $$
--   In particular $\operatorname{cc}(G)\le\operatorname{tw}(L(G))$, the first inequality of (5.26).
--
--   Combined with the line-graph tree decomposition built from a tree decomposition of $G$ (bags of size at most $\Delta(t+1)$), this yields $\operatorname{cc}(G)\le\Delta(G)(\operatorname{tw}(G)+1)-1$, Eq. (5.27).
--
--   **Formalization Note** A contraction sequence is the platform definition `AgnosticTNS.Supplement.IsContractionSeq` (a list of merges of current parts joined by an edge, ending with parts closed under reachability). Its complexity is `contrComplexity`, the maximum of $|\operatorname{cut}_G(A\cup B)|$ over the merges $(A,B)$. Edges are elements of `Sym2 (Fin n)` in `G.edgeFinset`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11 and its proof (first inequality of (5.26), construction 'Given a tree decomposition of L(G) of width k, a contraction sequence of complexity at most k can be constructed'), p.44; Markov–Shi [MS08, Proposition 4.2]

import Mathlib
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.MS

theorem contraction_seq_of_line_graph_td {n : ℕ} {ι : Type} [Fintype ι] (G : SimpleGraph (Fin n))
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Sym2 (Fin n))) (k : ℕ)
    (hsub : ∀ i, B i ⊆ G.edgeFinset)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i)
    (hadj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i)
    (hconn : ∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ k + 1) :
    ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps ≤ k := by sorry

end AgnosticTNS.Aux.MS
