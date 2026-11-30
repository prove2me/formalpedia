-- Prove2me | Theorems.hex_69.hex_86.Thm_AgnosticTNS_Aux_L511S_lemma_5_11_sharp
-- name    : AgnosticTNS.Aux.L511S.lemma_5_11_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:58.466026+00:00
-- url     : https://prove2.me/theorems/6986149a-b294-5d72-be50-b8f65c20e217
-- title:
--   Sharpened Lemma 5.11: $\mathrm{cc}(G)\le\mathrm{tw}(L(G))\le\max\{2\,\mathrm{cc}(G)-1,0\}$
-- statement:
--   This is a sharpened form of Lemma 5.11 (Eq. (5.26)) of Caro–McHugh–Strelchuk.
--
--   The paper states, for a connected simple graph $G$ with line graph $L(G)$,
--   $$
--   \operatorname{cc}(G)\le\operatorname{tw}(L(G))\le2\operatorname{cc}(G).
--   $$
--   We show the upper bound improves by one whenever $\operatorname{cc}(G)\ge1$:
--   $$
--   \operatorname{cc}(G)\ \le\ \operatorname{tw}(L(G))\ \le\ \max\{2\operatorname{cc}(G)-1,\,0\}.
--   $$
--   Here $\operatorname{tw}(L(G))$ is the minimum width ($\max_s|B_s|-1$) of a tree decomposition of $L(G)$. A tree decomposition of $L(G)$ is a finite tree with bags of edges of $G$ such that every edge lies in a bag, edges sharing an endpoint share a bag, and the bags containing a given edge form a connected subtree. $\operatorname{cc}(G)$ is the contraction complexity of Definition 5.4.
--
--   **Formalization Note** $\operatorname{tw}(L(G))$ is written out inline as in `AgnosticTNS.Aux.L511.lemma_5_11`. The bound is stated as `2 * cc G - 1` with truncated subtraction, which equals $\max\{2\operatorname{cc}(G)-1,0\}$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11, Eq. (5.26), and its proof (Eq. (5.28)), pp.44-45 — strengthening of the second inequality

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.L511S

theorem lemma_5_11_sharp {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    cc G ≤ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ∧
    sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ≤ 2 * cc G - 1 := by sorry

end AgnosticTNS.Aux.L511S
