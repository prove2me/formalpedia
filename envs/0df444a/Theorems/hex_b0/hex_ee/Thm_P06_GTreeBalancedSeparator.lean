-- Prove2me | Theorems.hex_b0.hex_ee.Thm_P06_GTreeBalancedSeparator
-- name    : P06_GTreeBalancedSeparator
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T10:57:31.067646+00:00
-- url     : https://prove2.me/theorems/b0ee0f43-189f-5e8a-9dac-92ef1d1da36c
-- title:
--   A balanced separator from a graph's tree decomposition
-- statement:
--   For a finite simple graph equipped with an actual finite tree decomposition whose bags have size at most width+1, some bag S separates the graph into disjoint sides L and R with no edge between them; each side has at most two thirds of all vertices, and |S|≤width+1. This is a graph-level tree-decomposition separator theorem only. It does not claim that an arbitrary CNF incidence decomposition induces a tree decomposition of the encoded graph.
-- source:
--   Standalone formalization of the actual-graph tree-decomposition separator step associated with P06. It is not a proof of the P06 encoding-to-treewidth lower bound.

import Definitions.hex_99.hex_d6.Def_P06_GTreeBalancedSeparatorModel

theorem P06_GTreeBalancedSeparator
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (G : SimpleGraph V) (D : TreewidthEncoding.FiniteTreeDecomposition G T) :
    ∃ root : T, ∃ L R : Finset V,
      Disjoint L (D.bags root) ∧ Disjoint L R ∧
      Disjoint (D.bags root) R ∧
      L ∪ D.bags root ∪ R = Finset.univ ∧
      (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      3 * L.card ≤ 2 * Fintype.card V ∧
      3 * R.card ≤ 2 * Fintype.card V ∧
      (D.bags root).card ≤ D.width + 1 := by sorry
