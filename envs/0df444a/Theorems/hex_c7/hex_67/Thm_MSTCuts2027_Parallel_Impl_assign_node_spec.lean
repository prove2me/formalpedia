-- Prove2me | Theorems.hex_c7.hex_67.Thm_MSTCuts2027_Parallel_Impl_assign_node_spec
-- name    : MSTCuts2027.Parallel.Impl.assign_node_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:16:10.936681+00:00
-- url     : https://prove2.me/theorems/c7676084-fea3-4c3a-9723-6822fe65aab3
-- title:
--   One internal node of $T(x)$ in DACAssignMincut: effect, footprint and cost
-- statement:
--   Fix a vertex $x$, a block position $l$, a round $j$ and an index $i$ (with $j+1<n$, $2i+1<n$). Suppose entry $i$ of round $j+1$ of $T(x)$ holds $w$, and its two children in round $j$ hold $w$ and $e$ in some order, where $x,w,e$ are distinct. Then the procedure for this node halts with work and depth at most $20$, reads only cell $0$, the node and its two children, the table entries $M(x,w)$, $M(w,e)$ and their real cells, writes only $M(x,e)$, $M(e,x)$ and their real cells, and copies into them
--
--   $$\begin{cases} M(w,e) \text{ and its value} & \text{if } \lambda(w,e)\le\lambda(x,w),\\ M(x,w) \text{ and its value} & \text{otherwise,}\end{cases}$$
--
--   where $\lambda(\cdot,\cdot)$ denotes the values stored in the real cells.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, DACAssignMincut (printed p. 22); Lemma 14(1)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem assign_node_spec : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x l j i w e : ℕ),
    IsReady n σ → x < n → l < n → j + 1 < n → 2 * i + 1 < n → w < n → e < n →
    x ≠ w → x ≠ e → w ≠ e →
    σ.mem (treeAddr n x l (j + 1) i) = (w : ℤ) →
    ((σ.mem (treeAddr n x l j (2 * i)) = (w : ℤ) ∧ σ.mem (treeAddr n x l j (2 * i + 1)) = (e : ℤ)) ∨
     (σ.mem (treeAddr n x l j (2 * i)) = (e : ℤ) ∧ σ.mem (treeAddr n x l j (2 * i + 1)) = (w : ℤ))) →
    ∃ o, Halts (machine P) algorithms Prog.pAssignNode [(x : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] σ o ∧
      (σ.rmem (lamAddr n w e) ≤ σ.rmem (lamAddr n x w) →
        o.store = ⟨Function.update (Function.update σ.mem (tableAddr n x e) (σ.mem (tableAddr n w e)))
            (tableAddr n e x) (σ.mem (tableAddr n w e)),
          Function.update (Function.update σ.rmem (lamAddr n x e) (σ.rmem (lamAddr n w e)))
            (lamAddr n e x) (σ.rmem (lamAddr n w e))⟩) ∧
      (¬ σ.rmem (lamAddr n w e) ≤ σ.rmem (lamAddr n x w) →
        o.store = ⟨Function.update (Function.update σ.mem (tableAddr n x e) (σ.mem (tableAddr n x w)))
            (tableAddr n e x) (σ.mem (tableAddr n x w)),
          Function.update (Function.update σ.rmem (lamAddr n x e) (σ.rmem (lamAddr n x w)))
            (lamAddr n e x) (σ.rmem (lamAddr n x w))⟩) ∧
      o.reads ⊆ assignNodeReads n x l j i w e ∧ o.writes = assignNodeWrites n x e ∧
      o.work ≤ 20 ∧ o.depth ≤ 20 := by sorry

end MSTCuts2027.Parallel.Impl
