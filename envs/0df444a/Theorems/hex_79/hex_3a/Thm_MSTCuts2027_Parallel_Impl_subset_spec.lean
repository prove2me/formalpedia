-- Prove2me | Theorems.hex_79.hex_3a.Thm_MSTCuts2027_Parallel_Impl_subset_spec
-- name    : MSTCuts2027.Parallel.Impl.subset_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:36:03.753177+00:00
-- url     : https://prove2.me/theorems/793a7311-3ac4-42b7-a716-8ca8ffdd0aaa
-- title:
--   AllPairsMincutforSubset (Algorithm 4, lines 4–18): correctness, footprint and cost
-- statement:
--   There are constants $c_W,c_D$ such that the following holds. Let $F$ be a symmetric real cut function on $n$ vertices and $P$ a correct single-pair procedure whose queries on distinct pairs have depth at most $D_P$ and work at most $W_P$. Let the memory be ready with the vertex array listing $0,1,\dots,n-1$, and let $0\le lo\le hi\le n$, $S=\{lo,\dots,hi-1\}$, $s=hi-lo$. Then AllPairsMincutforSubset$(S)$ halts; afterwards every pair of distinct vertices of $S$ satisfies the invariant of Appendix D ($M(u,v)=M(v,u)$ point to a $(u,v)$-mincut in a slot of a pair of $S$, and the real cells hold $\lambda_1(u,v)$); it writes only locations owned by vertices of $S$ and reads only those, cell $0$ and the vertex array; and
--
--   $$\text{work}\le c_W\,(s\lceil\log_2 s\rceil W_P+s^2+1),\qquad \text{depth}\le c_D\,(\lceil\log_2 s\rceil D_P+\lceil\log_2 s\rceil^2+1).$$
--
--   The footprint makes the two recursive calls on disjoint halves independent, which is how the recursion levels of Lemma 16 run concurrently.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 4 (printed p. 11), lines 4–18; Lemma 16; Analysis of Algorithm 4 (printed p. 25)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem subset_spec : ∃ cW cD : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n) (DP WP : ℕ),
    IsSymmetricCutFunction F → IsMincutOracle F P →
    (∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP) →
    ∀ (σ : Store ℝ) (lo hi : ℕ), IsReady n σ → IdOrd (n := n) σ → lo ≤ hi → hi ≤ n →
    ∃ o, Halts (machine P) algorithms Prog.pSubset [(lo : ℤ), (hi : ℤ)] σ o ∧
      Good F o.store (blockSet n lo hi) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ Owned n (blockSet n lo hi)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ Owned n (blockSet n lo hi) ∨ ℓ ∈ SharedLoc n) ∧
      o.work ≤ cW * ((hi - lo) * Nat.clog 2 (hi - lo) * WP + (hi - lo) ^ 2 + 1) ∧
      o.depth ≤ cD * (Nat.clog 2 (hi - lo) * DP + Nat.clog 2 (hi - lo) ^ 2 + 1) := by sorry

end MSTCuts2027.Parallel.Impl
