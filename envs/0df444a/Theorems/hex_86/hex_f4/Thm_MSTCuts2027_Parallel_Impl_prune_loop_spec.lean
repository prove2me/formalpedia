-- Prove2me | Theorems.hex_86.hex_f4.Thm_MSTCuts2027_Parallel_Impl_prune_loop_spec
-- name    : MSTCuts2027.Parallel.Impl.prune_loop_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:30.746258+00:00
-- url     : https://prove2.me/theorems/86f4ff37-45b2-4451-b811-00c67906c266
-- title:
--   The rounds of DACPruneEdges for one vertex (Algorithm 8, lines 4–9)
-- statement:
--   Let $L$ be a nonempty list of $s$ distinct vertices placed at positions $l,\dots,l+s-1$ (with $l+s\le n$), let $x\notin L$, and suppose every table entry $M(u,v)$ for distinct $u,v\in L$ points into the cut store. If the tree $T(x)$ is built up to round $j\le\lceil\log_2 s\rceil$, then the loop started at round $j$ with $\lceil s/2^j\rceil$ entries halts, builds $T(x)$ up to round $\lceil\log_2 s\rceil$, records that number of rounds, writes only cells of $T(x)$ and its rounds cell, reads only cell $0$, cells of $T(x)$, table entries of pairs of $L$ and the cut cells they point to, and satisfies
--
--   $$\text{work}\le c\,\lceil s/2^j\rceil,\qquad \text{depth}\le c\,(\lceil\log_2 s\rceil-j+1)$$
--
--   for a constant $c$ independent of all data.
--
--   Together with the initialisation of the leaves this gives Lemma 12's $O(|B|)$ work and $O(\log|B|)$ depth.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 8 (printed p. 21), lines 4–9; Lemma 12; recursion tree T(x) (printed p. 22)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem prune_loop_spec : ∃ c : ℕ, ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l : ℕ)
    (L : List (Fin n)) (j : ℕ),
    IsReady n σ → L ≠ [] → L.Nodup → l + L.length ≤ n → x ∉ L →
    (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
    j ≤ Nat.clog 2 L.length → TreeUpTo σ.mem x l L j →
    ∃ o, Halts (machine P) algorithms Prog.pPruneLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      TreeUpTo o.store.mem x l L (Nat.clog 2 L.length) ∧
      o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l)) ∧
      (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n L.toFinset L.toFinset ∨ ℓ ∈ ptrCells n σ.mem L.toFinset) ∧
      o.work ≤ c * roundSize L.length j ∧ o.depth ≤ c * (Nat.clog 2 L.length - j + 1) := by sorry

end MSTCuts2027.Parallel.Impl
