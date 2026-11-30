-- Prove2me | Theorems.hex_d1.hex_d7.Thm_FoundationsML_MultiClass_decision_tree_optimal_root_fragment_recursion
-- name    : FoundationsML.MultiClass.decision_tree_optimal_root_fragment_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:58:56.915138+00:00
-- url     : https://prove2.me/theorems/d1d7eebc-f942-549b-900d-531f944bff8d
-- title:
--   The bottom-up recursion $\mathrm{compute}_R$ finds the optimal root fragment (Mansour–McAllester, Theorem 9)
-- statement:
--   This is Theorem 9 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000). It states that the root-fragment bound of their Theorem 3 can be optimized by a bottom-up recursion.
--
--   A **root fragment** $R$ of a binary tree $T$ is a subtree containing the root in which every node either is a leaf of $R$ or has both of its children in $R$. Equivalently, it is a pruning of $T$: some internal nodes are collapsed into leaves. Each node $w$ of $T$ carries a real cost $c_w$, and the cost of a fragment is the sum of the costs of its leaves:
--   $$
--   \mathrm{cost}(R)=\sum_{w\in L(R)}c_w .
--   $$
--
--   **Theorem.** Let $F$ be any function on cost-annotated trees satisfying the recursion
--   $$
--   F(\mathrm{leaf}\ c)=c,\qquad F(\mathrm{node}\ c\ T_l\ T_r)=\min\bigl(c,\ F(T_l)+F(T_r)\bigr).
--   $$
--   Then for every tree $T$:
--
--   1. $F(T)\le\mathrm{cost}(R)$ for every root fragment (pruning) $R$ of $T$;
--   2. some root fragment $R$ of $T$ has $\mathrm{cost}(R)=F(T)$.
--
--   In other words, $F(T)=\min_R\mathrm{cost}(R)$.
--
--   In the source, the per-node penalty is
--   $$
--   \mathrm{eval}(T_w,S_w,|A_w|,\delta)=\sqrt{\frac{(\ln2)|T_w|}{2|S_w|}}+2\left(\sqrt{\frac{|A_w|}{|S_w|}}+\frac{|A_w|}{|S_w|}\right)+2\left(\sqrt{\frac{\ln(2/\delta)}{|S_w|}}+\frac{\ln(2/\delta)}{|S_w|}\right),
--   $$
--   and the bound for a fragment is $f(v;R)=\sum_{w\in L(R)}\frac{|S_w|}{|S_v|}\,\mathrm{eval}(w)$. With $c_w=|S_w|\,\mathrm{eval}(w)$ we get $|S_v|\,f(v;R)=\mathrm{cost}(R)$, and the source's recursion
--   $$
--   \mathrm{compute}_R(T_v)=\min\Bigl(\mathrm{eval}(v),\ \tfrac{|S_l|}{|S_v|}\mathrm{compute}_R(T_l)+\tfrac{|S_r|}{|S_v|}\mathrm{compute}_R(T_r)\Bigr)
--   $$
--   becomes the recursion for $F(T_v)=|S_v|\,\mathrm{compute}_R(T_v)$ above. Equations (4) and (5) of the source are the defining equations of the leaf costs. The theorem says that the best root fragment can be found in time linear in the total number of sample points reaching the nodes.
--
--   **Formalization Note** Trees, node costs, prunings, and leaf cost are `CostTree`, `IsPruning` and `leafCost` from the platform definition `FoundationsML_MultiClass_CostTree`. The recursion is passed as a hypothesis on an arbitrary function $F$ instead of being defined, and the costs are unnormalized (multiplied by $|S_v|>0$), as explained above.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 5, definition of compute_R and Theorem 9 with equations (4)-(5), pp. 73-74

import Mathlib
import Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass.CostTree in
theorem decision_tree_optimal_root_fragment_recursion (F : CostTree → ℝ) (hleaf : ∀ c, F (CostTree.leaf c) = c)
    (hnode : ∀ c l r, F (CostTree.node c l r) = min c (F l + F r)) (T : CostTree) :
    (∀ T' : CostTree, IsPruning T' T → F T ≤ leafCost T') ∧
      ∃ T' : CostTree, IsPruning T' T ∧ leafCost T' = F T := by sorry

end FoundationsML.MultiClass
