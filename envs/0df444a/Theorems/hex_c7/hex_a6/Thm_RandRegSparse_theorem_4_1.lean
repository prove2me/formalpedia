-- Prove2me | Theorems.hex_c7.hex_a6.Thm_RandRegSparse_theorem_4_1
-- name    : RandRegSparse.theorem_4_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:35:27.110867+00:00
-- url     : https://prove2.me/theorems/c7a6e289-c2f0-5803-a285-7b4a5a47372a
-- title:
--   Theorem 4.1 — lower bound on the matching loss of any transportation design under $\mathcal D_p$
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$, and suppose $D\sim\mathcal D_p$. For any graph $G$ with $n$ nodes and average degree $d=2|E|/n$:
--   $$L(G)\ge npq^d-\tfrac12\bigl(1-(1-2p)^n\bigr),$$
--   and, if $d$ is an integer,
--   $$L(G)\ge\tfrac12npq^d\bigl(1-(1-2p)^{n-d-1}\bigr).$$
--   Together, $L(G)\ge\max\{npq^d-\frac12(1-(1-2p)^n),\ \frac12npq^d(1-(1-2p)^{n-d-1})\}$.
--
--   Differences from the source:
--   - reading: second term of the maximum for every average degree d → second bound for integer average degree d; reason: (1 − 2p)^{n−d−1} is undefined for non-integer exponent when p > 1/2; footnote 1 (p. 9) rounds degrees and the proof uses Jensen over integer degrees (p. 38); excluded: non-integer d for the second term only
--   - encoding: L(G) ≥ max{A, B} → L(G) ≥ A and L(G) ≥ B; reason: equivalent
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Theorem 4.1, p. 15

import Mathlib
import Definitions.hex_61.hex_7a.Def_SparseMatchingDesign_matchingLoss
import Definitions.hex_48.hex_17.Def_SparseMatchingDesign_density

namespace RandRegSparse

/-- **Theorem 4.1** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Theorem 4.1, p. 15). Suppose `D ∼ D_p`, `q = 1 − p`. For any graph `G`
with `n` nodes and average degree `d`,
`L(G) ≥ max{npq^d − (1 − (1 − 2p)^n)/2, (1/2) npq^d (1 − (1 − 2p)^{n−d−1})}`.

**Formalization Note.** `L(G)` is the published `SparseMatchingDesign.matchingLoss p ⊤ G`
(benchmark `K_n = ⊤`, each station surviving with probability `p`) and the average degree is the
published `SparseMatchingDesign.density G = 2|E|/n`. The bound by the maximum is stated as the two
bounds. The first holds for every graph (`q^d` a real power). The second is stated when the average
degree is an integer `d`, where `(1 − 2p)^{n−d−1}` is defined for every `p` (for `p > 1/2` the base
is negative); for `n ≥ 1` a simple graph has `d ≤ n − 1`, so `n − d − 1` is the natural number. -/
theorem theorem_4_1 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) (G : SimpleGraph (Fin n)) :
    n * p * (1 - p) ^ (SparseMatchingDesign.density G) - (1 - (1 - 2 * p) ^ n) / 2 ≤
        SparseMatchingDesign.matchingLoss p ⊤ G ∧
      ∀ d : ℕ, SparseMatchingDesign.density G = d →
        1 / 2 * n * p * (1 - p) ^ d * (1 - (1 - 2 * p) ^ (n - d - 1)) ≤
          SparseMatchingDesign.matchingLoss p ⊤ G := by sorry

end RandRegSparse
