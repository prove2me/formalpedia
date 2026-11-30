-- Prove2me | Theorems.hex_91.hex_1e.Thm_FoundationsML_MultiClass_pruned_tree_lambda_unique
-- name    : FoundationsML.MultiClass.pruned_tree_lambda_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:35.797167+00:00
-- url     : https://prove2.me/theorems/911efad1-58de-4aa6-a0c5-ed428b959f0b
-- title:
--   Grow-then-prune: the smallest minimizer $\mathrm{tree}_\lambda$ of $G_\lambda$ (9.15) is unique
-- statement:
--   This formalizes the claim of Section 9.3.3 that, for the grow-then-prune objective (9.15), the smallest sub-tree $\mathrm{tree}_\lambda$ minimizing $G_\lambda$ is unique.
--
--   Let $\mathrm{tree}$ be a binary decision tree in which every node $n$ carries the cost $|n|F(n)$ it would incur as a leaf. Let $\lambda\in\mathbb R$, and for any pruning $\mathrm{tree}'$ of $\mathrm{tree}$, obtained by collapsing internal nodes into leaves, put
--   $$
--   G_\lambda(\mathrm{tree}')=\sum_{n\in\widetilde{\mathrm{tree}'}}|n|F(n)+\lambda\,|\widetilde{\mathrm{tree}'}| .
--   $$
--   Then there exists exactly one pruning $\mathrm{tree}_\lambda$ of $\mathrm{tree}$ such that
--
--   1. $\mathrm{tree}_\lambda$ minimizes $G_\lambda$ over all prunings of $\mathrm{tree}$, and
--   2. among all minimizers of $G_\lambda$, it has the smallest number of leaves.
--
--   This is the uniqueness statement for $\mathrm{tree}_\lambda$ that underlies the weakest-link pruning procedure. The pruning sequence $\mathrm{tree}^{(0)},\dots,\mathrm{tree}^{(n)}$ is built to contain these optimal sub-trees.
--
--   **Formalization Note** Trees, prunings, leaf counts and $G_\lambda$ are defined in `Definitions.Def_FoundationsML_MultiClass_CostTree`, with $\lambda$ written `lam`. The statement uses `∃!` with conditions 1 and 2. In the proof, the smallest minimizer is shown to be a pruning of every other minimizer.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, objective (9.15) and the sentence 'tree_λ can be shown to be unique', p. 227

import Mathlib
import Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree

open FoundationsML.MultiClass.CostTree

namespace FoundationsML.MultiClass

theorem pruned_tree_lambda_unique (lam : ℝ) (T : CostTree) :
    ∃! Ts : CostTree, IsPruning Ts T ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam Ts ≤ objective lam T') ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam T' = objective lam Ts →
        numLeaves Ts ≤ numLeaves T') := by sorry

end FoundationsML.MultiClass
