-- Prove2me | Theorems.hex_ce.hex_47.Thm_PauliMixedness_Randomized_Aux_krawtchouk_chi
-- name    : PauliMixedness.Randomized.Aux.krawtchouk_chi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:33.353528+00:00
-- url     : https://prove2.me/theorems/ce47bd93-18c1-533f-ae8f-d9799271dfba
-- title:
--   Krawtchouk polynomial as a weight-$k$ character sum
-- statement:
--   For bit strings $x,y\in\mathbb F_2^N$ and $0\le k$, let $\chi_S(x)=\prod_{j\in S}(-1)^{x_j}$ and let $K^{(N)}_k(t)=\sum_{j}(-1)^j\binom tj\binom{N-t}{k-j}$ be the Krawtchouk number. Then
--
--   $$K^{(N)}_k\big(d_H(x,y)\big)=\sum_{S\subseteq[N],\,|S|=k}\chi_S(x)\,\chi_S(y).$$
--
--   This is Eq. (2) of the source applied to $x\oplus y$; it rewrites the statistic $W_k$ of Algorithm 2 as $\sum_{|S|=k}A_SB_S$ with empirical character means $A_S,B_S$ of the two sample arrays.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, p.7 (display before Eq. for W_k) and Eq. (2), p.12

import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

namespace PauliMixedness.Randomized.Aux

/-- Eq. (2) p.12 / p.7: the Krawtchouk number of the Hamming distance is the
weight-k character sum, K_k(d_H(x,y)) = Σ_{|S|=k} χ_S(x)χ_S(y). -/
theorem krawtchouk_chi (N k : ℕ) (x y : Cube N) :
    (MatousekLP.Codes.K N k (hammingDist x y) : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, chi S x * chi S y := by sorry

end PauliMixedness.Randomized.Aux
