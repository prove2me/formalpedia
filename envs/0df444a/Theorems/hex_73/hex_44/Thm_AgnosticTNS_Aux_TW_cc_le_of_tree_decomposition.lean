-- Prove2me | Theorems.hex_73.hex_44.Thm_AgnosticTNS_Aux_TW_cc_le_of_tree_decomposition
-- name    : AgnosticTNS.Aux.TW.cc_le_of_tree_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:33:27.404576+00:00
-- url     : https://prove2.me/theorems/73441bcd-d9bd-5782-b5bc-4396923ce76a
-- title:
--   $\mathrm{cc}(G)\le\Delta(G)(t+1)-1$ from a width-$t$ tree decomposition (Eq. (5.27), Corollary 5.8)
-- statement:
--   This is Eq. (5.27) of Lemma 5.11, together with the construction in Corollary 5.8 of Caro–McHugh–Strelchuk, stated for a given tree decomposition.
--
--   Let $G=([n],E)$ be a simple graph with maximum degree $\Delta(G)$. Let $(\mathcal T,(B_s)_s)$ be a tree decomposition of $G$ of width at most $t$. That is, $\mathcal T$ is a finite tree and the bags $B_s\subseteq[n]$ satisfy $|B_s|\le t+1$, and:
--
--   1. every vertex lies in some bag;
--   2. the endpoints of every edge lie together in some bag;
--   3. for every vertex $v$, the nodes whose bags contain $v$ induce a connected subtree of $\mathcal T$.
--
--   Then there is a contraction sequence of $G$ (Definition 5.4) of complexity at most $\Delta(G)(t+1)-1$. Consequently
--   $$
--   \operatorname{cc}(G)\le\Delta(G)\,(t+1)-1 .
--   $$
--   Taking an optimal decomposition, $t=\operatorname{tw}(G)$, gives (5.27): $\operatorname{cc}(G)\le\Delta(G)(\operatorname{tw}(G)+1)-1$. Combined with Corollary 5.7, the contraction sequence yields the copy bound (5.18) of Corollary 5.8.
--
--   **Formalization Note** Contraction sequences, their complexity and $\operatorname{cc}$ are the platform definitions `AgnosticTNS.Supplement.IsContractionSeq`, `contrComplexity`, `cc`. The subtraction is truncated at $0$; for edgeless $G$ the bound is $0$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11, Eq. (5.27) and the last paragraph of its proof, pp.44-45; Corollary 5.8 and its proof, p.43

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.TW

theorem cc_le_of_tree_decomposition {n : ℕ} {ι : Type} [Fintype ι] (G : SimpleGraph (Fin n))
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Fin n)) (t : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1) :
    (∃ steps, IsContractionSeq G steps ∧
      contrComplexity G steps ≤ G.maxDegree * (t + 1) - 1) ∧
    cc G ≤ G.maxDegree * (t + 1) - 1 := by sorry

end AgnosticTNS.Aux.TW
