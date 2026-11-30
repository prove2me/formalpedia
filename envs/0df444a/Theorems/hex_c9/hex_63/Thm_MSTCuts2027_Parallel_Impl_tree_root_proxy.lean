-- Prove2me | Theorems.hex_c9.hex_63.Thm_MSTCuts2027_Parallel_Impl_tree_root_proxy
-- name    : MSTCuts2027.Parallel.Impl.tree_root_proxy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:14:46.792633+00:00
-- url     : https://prove2.me/theorems/c963bce3-7bd1-582c-af2b-a3b145266dca
-- title:
--   The root of the recursion tree $T(x)$ is a proxy edge (Lemma 12, correctness)
-- statement:
--   Let $F$ be a symmetric real cut function, $L$ a nonempty list of distinct vertices forming the set $B$, and $x\notin B$. Suppose the memory holds the complete recursion tree $T(x)$ towards $L$ (each internal node keeps the endpoint of its children's pair that the cut $M(u,v)$ keeps on the side of $x$), and every table entry $M(u,v)$ for distinct $u,v\in B$ points to a $(u,v)$-mincut. If the root of $T(x)$ holds the vertex $a$, then $(x,a)$ is a proxy edge from $x$ to $B$ for the stored cover $\mathcal C_B$ of $B$:
--
--   1. $a\in B$;
--   2. for every $v\in B$, either some cut of $\mathcal C_B$ is an $(x,v)$-mincut, or every $(x,a)$-mincut is an $(x,v)$-mincut;
--   3. for every $v\in B$, $\lambda_1(x,v)\le\lambda_1(x,a)$.
--
--   This is the correctness part of Lemma 12, and with it the two properties of Lemma 6, for the tree computed by Algorithm 8.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 8 (printed p. 21); Lemma 12; Lemma 6 properties 1–2 (printed p. 8); recursion tree T(x) (printed p. 22)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem tree_root_proxy : ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
    ∀ (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (a : Fin n),
    L ≠ [] → L.Nodup → x ∉ L → IsRecursionTree σ.mem x l L → TableOK F σ L.toFinset →
    σ.mem (treeAddr n x l (Nat.clog 2 L.length) 0) = ((a : ℕ) : ℤ) →
    IsProxyEdge F x L.toFinset (storedCover σ L.toFinset) a := by sorry

end MSTCuts2027.Parallel.Impl
