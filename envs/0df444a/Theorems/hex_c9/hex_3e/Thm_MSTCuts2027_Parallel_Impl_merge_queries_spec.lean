-- Prove2me | Theorems.hex_c9.hex_3e.Thm_MSTCuts2027_Parallel_Impl_merge_queries_spec
-- name    : MSTCuts2027.Parallel.Impl.merge_queries_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:46.915857+00:00
-- url     : https://prove2.me/theorems/c93edeb2-01c7-4e7a-a699-40d827d80f3a
-- title:
--   The mincut computations of MergeTree for the proxy edges, concurrently
-- statement:
--   Let $P$ be a correct single-pair procedure for $F$ whose queries on distinct pairs have depth at most $D_P$ and work at most $W_P$. Let the vertex array list a block $A$ at position $l_A$, let $B$ be disjoint from $A$, and suppose that for each $x\in A$ the rounds cell of $T(x)$ towards position $l_B$ holds some $r<n$ and the root entry of round $r$ holds a vertex $a_x\in B$ (the proxy edge). Then the procedure computing a mincut for each proxy edge halts; afterwards, for each $x\in A$, $M(x,a_x)=M(a_x,x)$ point to the cut slot of $(x,a_x)$, which holds an $(x,a_x)$-mincut, and both real cells of the pair hold $\lambda_1(x,a_x)$. It writes only the slot, table entries and real cells of the pairs $(x,a_x)$, $(a_x,x)$; it reads only cell $0$, the vertex array, the tree and rounds cells of $x$ and the real cells of the pairs $(x,a_x)$; and
--
--   $$\text{work}\le |A|\,(W_P+c)+c,\qquad \text{depth}\le D_P+c.$$
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 2 (printed p. 7), lines 4–5; Appendix D array M (printed p. 22); Appendix E item 1 (printed p. 24)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem merge_queries_spec : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n)
    (DP WP : ℕ) (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
    IsMincutOracle F P → (∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP) →
    IsReady n σ → OrdOK σ la LA → Disjoint LA.toFinset LB.toFinset → lb < n →
    (∀ x ∈ LA, ∃ r < n, ∃ a ∈ LB, σ.mem (roundsAddr n x lb) = (r : ℤ) ∧
      σ.mem (treeAddr n x lb r 0) = ((a : ℕ) : ℤ)) →
    ∃ o, Halts (machine P) algorithms Prog.pMergeQueries [(la : ℤ), (LA.length : ℤ), (lb : ℤ)] σ o ∧
      (∀ x ∈ LA, ∀ a : Fin n, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) →
        GoodEntry F o.store {x, a} x a) ∧
      (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ∃ a ∈ LB, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) ∧
        (ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨ ℓ = Loc.word (tableAddr n a x) ∨
          ℓ = Loc.real (lamAddr n x a) ∨ ℓ = Loc.real (lamAddr n a x))) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨
        ℓ = Loc.word (roundsAddr n x lb) ∨ ∃ a ∈ LB, ℓ = Loc.real (lamAddr n x a)) ∧
      o.work ≤ LA.length * (WP + c) + c ∧ o.depth ≤ DP + c := by sorry

end MSTCuts2027.Parallel.Impl
