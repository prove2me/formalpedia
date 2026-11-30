-- Prove2me | Theorems.hex_95.hex_8c.Thm_MSTCuts2027_Parallel_Impl_assign_loop_spec
-- name    : MSTCuts2027.Parallel.Impl.assign_loop_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:26.94968+00:00
-- url     : https://prove2.me/theorems/958ce726-97f0-4969-a38d-57f6385f0ea4
-- title:
--   DACAssignMincut for one vertex: correct pointers for all pairs $(x,y)$, $y\in B$
-- statement:
--   Let $F$ be a symmetric real cut function, $L$ a nonempty list of $s$ distinct vertices at positions $l,\dots,l+s-1$ ($l+s\le n$), and $x\notin L$. Suppose the memory holds the complete recursion tree $T(x)$ towards $L$, every pair of distinct vertices of $L$ satisfies the invariant (symmetric pointers to mincuts in slots of pairs of $L$, values $\lambda_1$), and the pair $(x,a)$ of the root entry $a$ satisfies it with slots in $L\cup\{x\}$. Then the top-down procedure started at round $j\le\lceil\log_2 s\rceil$ halts, and afterwards every pair $(x,y)$ with $y$ an entry of round $j$ satisfies the invariant with slots in $L\cup\{x\}$. It writes only the table entries and real cells of the pairs $(x,e)$, $(e,x)$, $e\in L$; it reads only cell $0$, cells of $T(x)$, table entries and real cells of pairs in $\{x\}\times L$ and $L\times L$; and
--
--   $$\text{work}\le c\,\lceil s/2^j\rceil,\qquad \text{depth}\le c\,(\lceil\log_2 s\rceil-j+1).$$
--
--   For $j=0$ the entries of round $0$ are all of $L$, which gives Lemma 13.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, DACAssignMincut (printed p. 22); Lemma 13; Appendix D invariant (printed p. 22)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem assign_loop_spec : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n)
    (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (j : ℕ),
    IsSymmetricCutFunction F →
    IsReady n σ → L ≠ [] → L.Nodup → l + L.length ≤ n → x ∉ L → j ≤ Nat.clog 2 L.length →
    IsRecursionTree σ.mem x l L → Good F σ L.toFinset →
    (∀ a : Fin n, σ.mem (treeAddr n x l (Nat.clog 2 L.length) 0) = ((a : ℕ) : ℤ) →
      GoodEntry F σ (insert x L.toFinset) x a) →
    ∃ o, Halts (machine P) algorithms Prog.pAssignLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      (∀ i < roundSize L.length j, ∀ y : Fin n,
        o.store.mem (treeAddr n x l j i) = ((y : ℕ) : ℤ) →
        GoodEntry F o.store (insert x L.toFinset) x y) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ assignCells n x L.toFinset) ∧
      (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n {x} L.toFinset ∨ ℓ ∈ tableCells n L.toFinset L.toFinset ∨
        ℓ ∈ lamCells n {x} L.toFinset ∨ ℓ ∈ lamCells n L.toFinset L.toFinset) ∧
      o.work ≤ c * roundSize L.length j ∧ o.depth ≤ c * (Nat.clog 2 L.length - j + 1) := by sorry

end MSTCuts2027.Parallel.Impl
