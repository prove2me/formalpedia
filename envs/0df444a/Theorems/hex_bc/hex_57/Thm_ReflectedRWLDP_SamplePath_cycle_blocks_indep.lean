-- Prove2me | Theorems.hex_bc.hex_57.Thm_ReflectedRWLDP_SamplePath_cycle_blocks_indep
-- name    : ReflectedRWLDP.SamplePath.cycle_blocks_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:20:45.36444+00:00
-- url     : https://prove2.me/theorems/bc5746af-4d9e-552a-903b-452634de05c7
-- title:
--   Regeneration: independent block sums of busy-period areas
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk driven by i.i.d. increments $U_1,U_2,\dots$ with $E(U)<0$ (standing assumptions of the paper). Let $T_0=0<T_1<T_2<\cdots$ be the successive return times of $X$ to $0$. Let
--   $$
--   W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p,\qquad j\ge1,
--   $$
--   be the area under $X^p$ during the $j$-th busy period.
--
--   **Statement.** Let $i_0\le i_1\le\cdots\le i_k$ be integers and let $c_1,\dots,c_k\in[0,\infty]$. Then
--
--   $$
--   P\Big(\sum_{j=i_{l-1}+1}^{i_l}W_j\ge c_l\ \text{ for } l=1,\dots,k\Big)=\prod_{l=1}^k P\Big(\sum_{j=1}^{i_l-i_{l-1}}W_j\ge c_l\Big).
--   $$
--
--   In words: block sums of busy-period areas over disjoint consecutive ranges of cycle indices are independent, and a block of $L$ consecutive cycles has the same law as the first $L$ cycles. This is the regenerative structure of the reflected walk at its returns to $0$ (pp. 6–7). The paper uses it in the proof of Lemma 3.2 (p. 11) to factor the joint tail probability of the block vector into a product of one-block probabilities.
--
--   **Formalization Note** The block sums are taken in $[0,\infty]$. Under the standing assumptions every $T_j$ is finite almost surely, so the convention for $W_j$ when the walk never returns is irrelevant.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, pp. 6-7 (renewal decomposition, busy-period areas W_j) and p. 11, proof of Lemma 3.2 (factorisation P(sum_{1}^{i1} W_j >= n a1, ..., sum_{i_{k-1}+1}^{ik} W_j >= n ak) = product of one-block probabilities)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- **Regeneration** (p. 11, proof of Lemma 3.2; renewal structure pp. 6–7): for consecutive cycle
index ranges `(i₀, i₁], (i₁, i₂], …, (i_{k−1}, i_k]`, the block sums of the busy-period areas `W_j`
are independent, and a block of `L` consecutive cycles has the law of the first `L` cycles. -/
theorem cycle_blocks_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (k : ℕ) (i : Fin (k + 1) → ℕ) (hi : Monotone i) (c : Fin k → ℝ≥0∞) :
    P {ω | ∀ l : Fin k, c l ≤ ∑ j ∈ Finset.Ioc (i l.castSucc) (i l.succ), W (chain U ω) p j} =
      ∏ l : Fin k,
        P {ω | c l ≤ ∑ j ∈ Finset.Ioc 0 (i l.succ - i l.castSucc), W (chain U ω) p j} := by
  sorry

end ReflectedRWLDP.SamplePath
