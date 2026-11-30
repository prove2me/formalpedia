-- Prove2me | Theorems.hex_bb.hex_88.Thm_MSTCuts2027_Parallel_Impl_prune_node_spec
-- name    : MSTCuts2027.Parallel.Impl.prune_node_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:48.666946+00:00
-- url     : https://prove2.me/theorems/bb885e85-120a-4e6b-a5ac-d9e560088fc1
-- title:
--   One internal node of $T(x)$ in DACPruneEdges: effect, footprint and cost
-- statement:
--   Fix a vertex $x$, a block position $l$, a round $j$ and an index $i$ with $2i+1<n$ and $j+1<n$. Suppose entries $2i$ and $2i+1$ of round $j$ of the tree $T(x)$ hold vertices $u,v$, and the table entry $M(u,v)$ holds an address $p$ with $p+n$ at most the word size. Then the procedure for node $(j,i)$ halts with work and depth at most $10$, writes only entry $i$ of round $j+1$, stores there the survivor
--
--   $$\mathrm{survivor}(p,x,u,v)=\begin{cases}u & \text{if the cut at } p \text{ keeps } x \text{ on the side of } u,\\ v & \text{otherwise,}\end{cases}$$
--
--   and reads only cell $0$, the two child entries, the table entry $M(u,v)$, the cut cells $p+x$, $p+u$, and its own output cell.
--
--   This is Lemma 14(1) for DACPruneEdges, with the exact footprint needed for Lemma 14(2).
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 8 (printed p. 21), lines 6–7; recursion tree T(x) (printed p. 22); Lemma 14(1)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem prune_node_spec : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x l j i u v p : ℕ),
    IsReady n σ → x < n → l < n → j + 1 < n → 2 * i + 1 < n → u < n → v < n →
    σ.mem (treeAddr n x l j (2 * i)) = (u : ℤ) → σ.mem (treeAddr n x l j (2 * i + 1)) = (v : ℤ) →
    σ.mem (tableAddr n u v) = (p : ℤ) → p + n ≤ wordBound n →
    ∃ o, Halts (machine P) algorithms Prog.pPruneNode [(x : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] σ o ∧
      o.store = { σ with mem := Function.update σ.mem (treeAddr n x l (j + 1) i) (survivor σ.mem p x u v) } ∧
      o.reads ⊆ pruneNodeReads n x l j i u v p ∧
      o.writes = {Loc.word (treeAddr n x l (j + 1) i)} ∧ o.work ≤ 10 ∧ o.depth ≤ 10 := by sorry

end MSTCuts2027.Parallel.Impl
