-- Prove2me | Theorems.hex_70.hex_5d.Thm_FoundationsML_MultiClass_pruned_tree_lambda_nested
-- name    : FoundationsML.MultiClass.pruned_tree_lambda_nested
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:05.327018+00:00
-- url     : https://prove2.me/theorems/705d8dcd-b894-4e35-bdc6-94182dcc65bf
-- title:
--   Grow-then-prune: optimal sub-trees are nested, $\lambda\le\lambda'\Rightarrow \mathrm{tree}_{\lambda'}\preceq\mathrm{tree}_\lambda$
-- statement:
--   This shows that the optimal pruned trees $\mathrm{tree}_\lambda$ of the grow-then-prune method (Section 9.3.3) are nested: a larger regularization parameter yields a pruning of the tree obtained with a smaller one.
--
--   Let $\mathrm{tree}$ be a binary decision tree whose nodes carry the costs $|n|F(n)$, and let $G_\lambda$ be the objective (9.15). For $\lambda\in\mathbb R$, let $\mathrm{tree}_\lambda$ be a pruning of $\mathrm{tree}$ that minimizes $G_\lambda$ and has the smallest number of leaves among the minimizers; it is unique by `FoundationsML.MultiClass.pruned_tree_lambda_unique`. If $\lambda\le\lambda'$, then
--   $$
--   \mathrm{tree}_{\lambda'}\ \text{is a pruning of}\ \mathrm{tree}_{\lambda}.
--   $$
--
--   As $\lambda$ increases, the optimal sub-trees therefore form a decreasing chain under pruning. Only finitely many distinct prunings exist, so this chain consists of finitely many nested sub-trees of $\mathrm{tree}$. This is the structure exploited by the nested sequence $\mathrm{tree}^{(0)}\supseteq\dots\supseteq\mathrm{tree}^{(n)}$ of the weakest-link pruning procedure, among whose elements $\mathrm{tree}_\lambda$ is found.
--
--   **Formalization Note** $\mathrm{tree}_\lambda$ and $\mathrm{tree}_{\lambda'}$ enter through their defining properties: `IsPruning`, minimality of `objective`, and minimality of `numLeaves` among minimizers. Definitions are in `Definitions.Def_FoundationsML_MultiClass_CostTree`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, objective (9.15) and the nested pruning sequence, pp. 227-228

import Mathlib
import Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree

open FoundationsML.MultiClass.CostTree

namespace FoundationsML.MultiClass

theorem pruned_tree_lambda_nested (lam lam' : ℝ) (hle : lam ≤ lam') (T Ts Ts' : CostTree)
    (hTs : IsPruning Ts T ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam Ts ≤ objective lam T') ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam T' = objective lam Ts →
        numLeaves Ts ≤ numLeaves T'))
    (hTs' : IsPruning Ts' T ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam' Ts' ≤ objective lam' T') ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam' T' = objective lam' Ts' →
        numLeaves Ts' ≤ numLeaves T')) :
    IsPruning Ts' Ts := by sorry

end FoundationsML.MultiClass
