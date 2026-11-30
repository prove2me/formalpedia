-- Prove2me | Theorems.hex_ad.hex_e0.Thm_AgnosticTNS_Aux_R614_lemma_6_13
-- name    : AgnosticTNS.Aux.R614.lemma_6_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:42:27.746435+00:00
-- url     : https://prove2.me/theorems/ade019a7-cd21-58b3-8631-2f9a8c97d78d
-- title:
--   Removing empty bags from a tree-cut decomposition (Lemma 6.13)
-- statement:
--   **Lemma 6.13 (Removing empty bags).** Let $G=([n],E)$ be a graph with $n\ge 1$ vertices, and let $(\mathcal T,X)$ be a tree-cut decomposition of $G$ of width at most $k$, where $X=\{X_s : s\in V(\mathcal T)\}$ is a near partition of $V(G)$ (some bags may be empty). Then there are a tree $\hat T$ on vertex set $[m]$ and a partition $\hat X=\{\hat X_t : t\in V(\hat T)\}$ of $V(G)$ into nonempty bags such that:
--
--   1. every bag $\hat X_t$ is one of the (nonempty) bags $X_s$ of the original decomposition;
--   2. for every edge $f=\{t,t'\}\in E(\hat T)$, the set $A_f\subseteq V(G)$ of vertices in the bags on the $t'$-side of $\hat T-f$ equals the union of the bags on one side of some edge of $\mathcal T$, so the cut of $V(G)$ induced by $\hat T-f$ is a cut induced by an edge of $\mathcal T$;
--   3. every bag has size at most $k$, $|\hat X_t|\le k$, and every such cut has size at most $k$:
--
--   $$
--   |\mathrm{cut}_G(A_f)|\le k\qquad\text{for all } f\in E(\hat T).
--   $$
--
--   The lemma turns a tree-cut decomposition into a tree-indexed partition with nonempty bags. This is the input of Theorem 6.14 (rerouting a tensor network state on $G$ to a tree tensor network on $\hat T$). The removal keeps the bounds on bag sizes and on the cuts induced by tree edges.
--
--   **Formalization Note** Conclusions 1–2, together with "$\hat T$ is a tree" and "$\hat X$ is a partition into nonempty bags", form the predicate `IsEmptyBagRemoval`. Conclusion 3 is stated separately. "Of width $k$" is read as `tcWidth G D ≤ k`. The hypothesis $n\ge1$ excludes the empty graph: when $n=0$ every bag is empty and no tree on an empty vertex set exists.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission), Lemma 6.13 (Removing empty bags), p.55, conclusions 1–3 and Eq. (6.29)

import Mathlib
import Definitions.hex_4c.hex_9b.Def_AgnosticTNS_Supplement_tcw
import Definitions.hex_45.hex_df.Def_AgnosticTNS_Supplement_IsEmptyBagRemoval
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.R614

theorem lemma_6_13 (n k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hw : tcWidth G D ≤ k) :
    ∃ (m : ℕ) (That : SimpleGraph (Fin m)) (Xhat : Fin m → Finset (Fin n)),
      IsEmptyBagRemoval D That Xhat ∧ (∀ t, (Xhat t).card ≤ k) ∧
      ∀ t t', That.Adj t t' → (cut G ((treeSide That t t').biUnion Xhat)).card ≤ k := by sorry

end AgnosticTNS.Aux.R614
