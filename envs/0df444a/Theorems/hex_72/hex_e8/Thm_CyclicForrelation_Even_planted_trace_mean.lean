-- Prove2me | Theorems.hex_72.hex_e8.Thm_CyclicForrelation_Even_planted_trace_mean
-- name    : CyclicForrelation.Even.planted_trace_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:26.994079+00:00
-- url     : https://prove2.me/theorems/72e83ed0-6680-40f5-a8a2-2bdafaad5efe
-- title:
--   Eq. (12): $T_{2m}=N^{-1}\sum_y B(y)$
-- statement:
--   Let $m\ge2$, shifts $t\in G^{m-1}$, masks $A_0,\dots,A_{m-2}:G\to\{\pm1\}$ and a sign function $B:G\to\{\pm1\}$ be arbitrary, and let $f$ be the $2m$-tuple of Construction 2 with the last oracle replaced by $F(y)=B(y)\prod_j A_j(y+t_j)$. Then the normalized cyclic trace is the mean of $B$:
--   $$T_{2m}(f)=\frac1N\operatorname{Tr}(H^{\otimes n}D_BH^{\otimes n})=\frac1N\sum_{y\in\mathbb F_2^n}B(y).$$
--
--   This identity turns the lower bound for estimating $T_{2m}$ into a problem of estimating the bias of the hidden signs $B$.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 11, Eq. (12) (proof of Theorem 4).

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- Eq. (12): for Construction 2 with final sign function B, T_{2m} = N⁻¹ Σ_y B(y). -/
theorem planted_trace_mean (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    cyclicTrace (plantedTuple t A B) = (∑ y, signValue (B y)) / (cubeSize n : ℝ) := by sorry

end CyclicForrelation.Even
