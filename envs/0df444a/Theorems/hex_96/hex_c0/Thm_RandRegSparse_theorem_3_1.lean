-- Prove2me | Theorems.hex_96.hex_c0.Thm_RandRegSparse_theorem_3_1
-- name    : RandRegSparse.theorem_3_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:38:13.345479+00:00
-- url     : https://prove2.me/theorems/96c0e73c-ba36-5164-a056-b8e15797db7f
-- title:
--   Theorem 3.1 — lower bound on the expected loss of any process flexibility design under $\mathcal D_p$
-- statement:
--   There is an absolute constant $c>0$ such that the following holds for every $p\in(0,1)$, $q=1-p$. Suppose $D\sim\mathcal D_p$, and let $G$ be any bipartite graph with $n$ nodes on each side and integer average degree $d$ (that is, $|E|=nd$). Then
--   $$L(G)\ge P\{\mathrm{Bin}(n-d,p)\ge np\}\cdot nq^d,$$
--   and, if $d<n$,
--   $$P\{\mathrm{Bin}(n-d,p)\ge np\}\cdot nq^d\ge\Bigl(\frac12-\frac{dp}{\sqrt{2\pi(n-d)pq}}-\frac{c(1-2pq)}{\sqrt{(n-d)pq}}\Bigr)nq^d.$$
--
--   Differences from the source:
--   - reading: any bipartite graph with average degree d (real) → graphs whose average degree d is an integer (|E| = n·d, d ∈ ℕ); reason: Bin(n − d, p) is defined only for integer n − d; footnote 1 (p. 9) rounds degrees, and the proof applies Jensen over integer degrees (pp. 27–28); excluded: non-integer average degrees
--   - reading: second inequality for every d → second inequality for d < n; reason: its right side divides by √((n − d)pq), which is 0 at d = n
--   - reading: "c > 0 is a fixed constant" → one constant c chosen before p, n, d and G; reason: c is the Berry–Esseen constant of the proof, which is absolute
--   - encoding: bipartite graph G, L(G) = E_{D∼D_p}[L(G,D)] → edge relation E; finite sum SparseMatchingDesign.expectation n p over active sets S of flexLoss E (1_S/p); reason: D_p is 1/p on a random set keeping each node with probability p (p. 5)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Theorem 3.1, p. 9

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_72.hex_a8.Def_RandRegSparse_Binomial
import Definitions.hex_b0.hex_e2.Def_SparseMatchingDesign_expectation

namespace RandRegSparse

/-- **Theorem 3.1** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Theorem 3.1, p. 9). Suppose `D ∼ D_p`, `q = 1 − p`. The expected loss
of any bipartite graph `G` with `n` nodes on each side and average degree `d` satisfies
`L(G) ≥ P{Bin(n − d, p) ≥ np} · nq^d ≥ (1/2 − dp/√(2π(n−d)pq) − c(1 − 2pq)/√((n−d)pq)) nq^d`,
where `c > 0` is a fixed constant.

**Formalization Note.** `G` is its edge relation `E` on `Fin n × Fin n`; its average degree is
`|E|/n`, here an integer `d` (`|E| = nd`). `L(G) = E_{D∼D_p}[L(G, D)]` is the finite sum
`SparseMatchingDesign.expectation n p` over the active set `S` (each node kept with probability
`p`) of `L(G, 1_S/p)`. `c` is one absolute constant, chosen before `p, n, d, G`. The second
inequality needs `d < n` (its right side divides by `√((n−d)pq)`). -/
theorem theorem_3_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p < 1 → ∀ n d : ℕ, ∀ E : Fin n → Fin n → Prop,
      {ij : Fin n × Fin n | E ij.1 ij.2}.ncard = n * d →
      binomTail (n - d) p (n * p) * n * (1 - p) ^ d ≤
          SparseMatchingDesign.expectation n p (fun S => flexLoss E (bernoulliDemand p S)) ∧
        (d < n →
          (1 / 2 - d * p / Real.sqrt (2 * Real.pi * ((n : ℝ) - d) * p * (1 - p)) -
              c * (1 - 2 * p * (1 - p)) / Real.sqrt (((n : ℝ) - d) * p * (1 - p))) *
              n * (1 - p) ^ d ≤
            binomTail (n - d) p (n * p) * n * (1 - p) ^ d) := by sorry

end RandRegSparse
