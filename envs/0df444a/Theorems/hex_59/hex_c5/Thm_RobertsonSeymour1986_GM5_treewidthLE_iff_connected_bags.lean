-- Prove2me | Theorems.hex_59.hex_c5.Thm_RobertsonSeymour1986_GM5_treewidthLE_iff_connected_bags
-- name    : RobertsonSeymour1986.GM5.treewidthLE_iff_connected_bags
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:29:25.165546+00:00
-- url     : https://prove2.me/theorems/59c5c827-24fc-5b35-826b-57f1d64fa50c
-- title:
--   Treewidth via connected occurrence sets of bags
-- statement:
--   The published path-based definition of treewidth at most $k$ is equivalent to a finite tree decomposition of the same width in which the bags containing each graph vertex induce a connected subtree. The equivalence preserves the decomposition tree and the bags.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE

namespace RobertsonSeymour1986.GM5

theorem treewidthLE_iff_connected_bags {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    TreewidthLE G k ↔ ∃ (T : Type) (_ : Fintype T) (tree : SimpleGraph T) (bag : T → Finset V),
      tree.IsTree ∧ (∀ v, ∃ t, v ∈ bag t) ∧
      (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t) ∧
      (∀ v, (tree.induce {t | v ∈ bag t}).Connected) ∧ ∀ t, (bag t).card ≤ k+1 := by sorry

end RobertsonSeymour1986.GM5
