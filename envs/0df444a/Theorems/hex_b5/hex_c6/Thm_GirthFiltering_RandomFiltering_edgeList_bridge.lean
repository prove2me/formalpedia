-- Prove2me | Theorems.hex_b5.hex_c6.Thm_GirthFiltering_RandomFiltering_edgeList_bridge
-- name    : GirthFiltering.RandomFiltering.edgeList_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:08.855651+00:00
-- url     : https://prove2.me/theorems/b5c61367-296a-5505-b323-d2f83c5331f3
-- title:
--   Graph cycles versus list cycles of the input records
-- statement:
--   Let $G$ be a finite labelled multigraph with edges $e\in\{0,\dots,m-1\}$.
--
--   1. For every label vector $X$ and every Boolean predicate $p$ on edges, the list of input records of the edges satisfying $p$ contains a cycle if and only if $G$ has a cycle all of whose edges satisfy $p$.
--   2. For every extended-real labelling $Y$ and real $t$,
--   $$t\le T_G(Y)=\sup_{C}\min_{e\in C}Y(e)\iff\exists\text{ a cycle }C\text{ of }G\text{ with }Y(e)\ge t\text{ for all }e\in C.$$
--   3. For real labels $X$, the list threshold of the input record list equals the graph's critical threshold $T_G(X)$.
--   4. $T_G(X)$ equals the filtering supremum $\sup\{t\in\mathbb R: H_t\text{ has a cycle}\}$, and $t\le T_G(X)$ holds exactly when the filtered graph $H_t=\{e: X_e\ge t\}$ retains a cycle.
--
--   These statements identify the graph-level threshold $T$ of the paper with the quantity computed by the list program.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, p. 3 (definition of $H_t$ and $T$) and Section 1.2 (p. 2)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem edgeList_bridge (G : WeightedGraph) :
    (∀ (X : Fin G.q → ℝ) (p : Fin G.q → Bool),
      ListCyclic (((List.finRange G.q).filter p).map
        (fun e => (⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, X e⟩ : ActiveEdge))) ↔
      ∃ C : Cycle G, ∀ i, p (C.edge i) = true) ∧
    (∀ (Y : Fin G.q → EReal) (t : ℝ),
      (t : EReal) ≤ criticalThreshold G Y ↔ ∃ C : Cycle G, ∀ i, (t : EReal) ≤ Y (C.edge i)) ∧
    (∀ X : Fin G.q → ℝ,
      listThreshold (edgeList G X) = criticalThreshold G (fun e => (X e : EReal))) ∧
    (∀ X : Fin G.q → ℝ,
      criticalThreshold G (fun e => (X e : EReal)) = filterThreshold G X ∧
      ∀ t : ℝ, (t : EReal) ≤ criticalThreshold G (fun e => (X e : EReal)) ↔
        Survives G X t) := by sorry

end GirthFiltering.RandomFiltering
