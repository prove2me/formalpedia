-- Prove2me | Theorems.hex_b5.hex_3e.Thm_CyclicForrelation_Even_Supplement_odd_planted_trace
-- name    : CyclicForrelation.Even.Supplement.odd_planted_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:44.437318+00:00
-- url     : https://prove2.me/theorems/b53e0532-40fd-4919-84ee-58497b631416
-- title:
--   Eq. (22): $T_{2m+1}=N^{-1}\sum_y w_yB(y)$
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. The odd lift of Construction 2 (proof of Theorem 8) takes the even tuple $g_1,\dots,g_{2m}$ of Construction 2 with final oracle $g_{2m}(y)=B(y)\prod_jA_j(y+t_j)$, multiplies $g_1$ and $g_{2m}$ by $Q$, and appends $f_{2m+1}=Q\chi_\eta$. For every choice of shifts $t$, masks $A$ and sign function $B$,
--   $$T_{2m+1}(f)=\frac1N\sum_{y\in G}w_y\,B(y),\qquad w_y=\big(D_QHD_{Q\chi_\eta}HD_QH\big)_{yy}.$$
--
--   This expresses the odd-cycle trace of the hard instance as a weighted mean of the hidden signs, which is what the collision and testing arguments of Theorem 8 need.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 15, Eq. (22) (proof of Theorem 8).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Eq. (22): for the odd lift of Construction 2 with final sign function B,
T_{2m+1} = N⁻¹ Σ_y w_y B(y), where w_y are the diagonal entries of D_Q H D_{Qχ_η} H D_Q H. -/
theorem odd_planted_trace (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    cyclicTrace (oddPlantedTuple t A B) =
      (∑ y, capWeight n y * signValue (B y)) / (cubeSize n : ℝ) := by sorry

end CyclicForrelation.Even.Supplement
