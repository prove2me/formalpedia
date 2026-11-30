-- Prove2me | Theorems.hex_79.hex_10.Thm_RecoveryStorage3SUM_Tradeoff_fn_structure_count
-- name    : RecoveryStorage3SUM.Tradeoff.fn_structure_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:34:23.831916+00:00
-- url     : https://prove2.me/theorems/7910855f-50d7-5561-9021-84ce072aaa55
-- title:
--   Figure 2: $JKL\le 6c_Jc_K n^{\delta}\log^4 n$ FN structures
-- statement:
--   The number of FN structures, from Figure 2, p.8: '$J=\Theta(\log n)$ runs, $K=\Theta(\log n)$ partitions per run, $L=\tilde O(n^\delta)$ FN-structures per partition.'
--
--   Let $n>1$ and $\delta\in\mathbb R$, and let $J,K\ge0$ satisfy $J\le c_J\log n$ and $K\le c_K\log n$. With $L=6n^\delta\log^2n$ parts per partition (Section 3),
--
--   $$J\,K\,L\le6\,c_Jc_K\,n^\delta\log^4n .$$
--
--   So the data structure stores $\tilde O(n^\delta)$ FN structures in total. Each execution of $\mathrm{Recover}(r)$ queries the $KL=\tilde O(n^\delta)$ structures of its run, each in $\tilde O(T)$ time, which gives the $\tilde O(KLT)=\tilde O(n^{\delta+t})$ term of the query time in Section 5.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Figure 2 ('J = Theta(log n) runs, K = Theta(log n) partitions per run, L = O~(n^delta) FN-structures per partition'), p.8; L := 6 n^delta log^2 n, Section 3, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Figure 2, p.8 ("`J = Θ(log n)` runs, `K = Θ(log n)` partitions per run, `L = Õ(n^δ)` FN
structures per partition"): with `J ≤ c_J log n`, `K ≤ c_K log n` and `L = 6 n^δ log² n`,
the number of FN structures is `J K L ≤ 6 c_J c_K n^δ log⁴ n`. -/
theorem fn_structure_count (n δ J K cJ cK : ℝ) (hn : 1 < n) (hJ0 : 0 ≤ J) (hK0 : 0 ≤ K)
    (hJ : J ≤ cJ * Real.log n) (hK : K ≤ cK * Real.log n) :
    J * K * (6 * n ^ δ * Real.log n ^ 2) ≤ 6 * cJ * cK * n ^ δ * Real.log n ^ 4 := by sorry

end RecoveryStorage3SUM.Tradeoff
