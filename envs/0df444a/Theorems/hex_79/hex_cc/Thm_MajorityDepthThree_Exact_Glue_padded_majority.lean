-- Prove2me | Theorems.hex_79.hex_cc.Thm_MajorityDepthThree_Exact_Glue_padded_majority
-- name    : MajorityDepthThree.Exact.Glue.padded_majority
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:42.00251+00:00
-- url     : https://prove2.me/theorems/79cc6887-a712-4ab2-ac77-7209bc58b2ac
-- title:
--   Padded clique construction: $\theta_{\lceil n/2\rceil}=6^{\lfloor n/4\rfloor}$
-- statement:
--   For $n=4m+j$ ($0\le j<4$) let $P_n$ be the monotone 3-CNF on $\{0,\dots,n-1\}$ consisting of all $3$-subsets of each block $\{4b,\dots,4b+3\}$ ($b<m$), together with unit clauses $(x)$ for $4m\le x<4m+\lceil j/2\rceil$. Then $P_n$ is valid, of width at most three, monotone, $u$-threshold for $u=\lceil n/2\rceil$, and
--
--   $$\theta_u(P_n)=6^{\lfloor n/4\rfloor}.$$
--
--   This is the extremal construction (copies of $K^{(3)}_4$) behind the equality case of Theorem 1.4 and the upper bound of Corollary 1.5.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.4 Theorem 1.4 (equality for 4|n), p.8 Section 3.1 cliques K_4^(3), p.7 Fact 2.10

import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Glue

theorem padded_majority (n : ℕ) :
    ValidCNF (Finset.univ : Finset (Fin n)) (paddedMajorityCNF n) ∧
    Width 3 (paddedMajorityCNF n) ∧ Monotone (paddedMajorityCNF n) ∧
    Threshold Finset.univ (paddedMajorityCNF n) (majorityThreshold n) ∧
    theta Finset.univ (paddedMajorityCNF n) (majorityThreshold n) = 6 ^ (n / 4) := by sorry

end MajorityDepthThree.Exact.Glue
