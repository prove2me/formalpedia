-- Prove2me | Theorems.hex_b6.hex_bb.Thm_ReflectedRWLDP_SamplePath_cycle_sum_upper
-- name    : ReflectedRWLDP.SamplePath.cycle_sum_upper
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:46.607826+00:00
-- url     : https://prove2.me/theorems/b6bb52d7-7960-59a2-b92a-e6d4c1d011f5
-- title:
--   Upper bound for $P(\sum_{j\le ns}W_j\ge na)$
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk driven by i.i.d. increments $U_1,U_2,\dots$ under the standing assumptions of the paper. Let $T_0=0<T_1<T_2<\cdots$ be its successive return times to $0$, and for $j\ge1$ put $\tau_j=T_j-T_{j-1}$ and $W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p$. The pairs $(\tau_j,W_j)$ are i.i.d. Let $N(t)=\sup\{j: T_j\le t\}$ be the associated renewal counting process, and let $\alpha=1/(1+p)$.
--
--   **Statement.** For every $s\ge0$ and every real $a$,
--   $$
--   \limsup_{n\to\infty}\frac1{n^\alpha}\log P\Big(\sum_{j=1}^{\lfloor ns\rfloor}W_j\ge na\Big)\le -B^*_0\,\big(a-s\,EW_1\big)_+^{\alpha}.
--   $$
--
--   This is the marginal upper bound for sums of busy-period areas that the proof of Lemma 3.2 obtains "from Result B.1 and Theorem 2.2" (p. 11). It applies the heavy-tailed (Weibull) large-deviation principle for sums of i.i.d. variables to the cycle areas $W_j$, whose tail $P(W_1\ge x)=e^{-B^*_0x^\alpha(1+o(1))}$ is given by Theorem 2.2. Its main use is to bound the probability of each block in the upper bound (3.2).
--
--   **Formalization Note** Probabilities are compared on the scale $(n^\alpha)^{-1}\log$ in the extended reals, and $B^*_0\in[0,\infty]$.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 11, proof of Lemma 3.2 (upper bound (3.5), 'from Result B.1 and Theorem 2.2'); Result B.1 p. 37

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

/-- **Upper tail of sums of busy-period areas** (p. 11, via Result B.1 and Theorem 2.2): for `s ≥ 0`
and real `a`, `limsup_n n^{−α} log P(∑_{j=1}^{⌊ns⌋} W_j ≥ n a) ≤ −B*₀ (a − s E W₁)_+^α`. -/
theorem cycle_sum_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ)
    (p : ℝ) (h : Standing P U p) (s a : ℝ) (hs : 0 ≤ s) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal (n * a) ≤
          ∑ j ∈ Finset.Ioc 0 ⌊(n : ℝ) * s⌋₊, W (chain U ω) p j})) atTop ≤
      -((Bstar P U p 0 * ENNReal.ofReal
          ((max (a - s * (∫⁻ ω, W (chain U ω) p 1 ∂P).toReal) 0) ^ alpha p) : ℝ≥0∞) : EReal) := by
  sorry

end ReflectedRWLDP.SamplePath
