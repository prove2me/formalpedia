-- Prove2me | Theorems.hex_7d.hex_5e.Thm_ReflectedRWLDP_SamplePath_monotone_M1_subseq
-- name    : ReflectedRWLDP.SamplePath.monotone_M1_subseq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:45:26.940744+00:00
-- url     : https://prove2.me/theorems/7d5ea874-b784-5e1c-90ce-5e6b01dc4d96
-- title:
--   Bounded nondecreasing paths are relatively compact in $M_1'$
-- statement:
--   Let $\mathbb D[0,1]$ be the space of càdlàg paths on $[0,1]$ with the $M_1'$ metric $d_{M_1'}$ (Definition 2.2). Let $M\in\mathbb R$ and let $(\xi_n)_{n\ge0}$ be paths in $\mathbb D[0,1]$ such that, for every $n$,
--
--   1. $\xi_n$ is nondecreasing on $[0,1]$,
--   2. $\xi_n(0)\ge 0$, and
--   3. $\xi_n(1)\le M$.
--
--   Then there are a path $\xi\in\mathbb D[0,1]$ and a strictly increasing sequence of indices $(n_k)$ with
--   $$d_{M_1'}(\xi_{n_k},\xi)\longrightarrow 0\qquad (k\to\infty).$$
--
--   In words, the set $K_M=\{\xi\ \text{nondecreasing},\ \xi(0)\ge0,\ \|\xi\|_\infty\le M\}$ used in the proof of Lemma 3.7 is relatively sequentially compact in $(\mathbb D[0,1],d_{M_1'})$. The paper uses this through Proposition A.2 of its reference [3] (pointwise convergence in $K_M$ implies $M_1'$ convergence) combined with Helly's selection theorem. It gives the compactness of the level sets of $I_Z$ and the exponential tightness in the upper bound of Lemma 3.7.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 15, proof of Lemma 3.7 (set K_M and 'From Proposition A.2 of [3], ... pointwise convergence in K_M implies the convergence w.r.t. the M1' topology'); Helly's selection theorem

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

/-- **Relative compactness of bounded nondecreasing paths in `M₁′`** (used in the proof of Lemma 3.7,
p. 15, via Proposition A.2 of [3] and Helly's selection theorem): every sequence of paths in
`𝔻[0,1]` that are nondecreasing on `[0,1]` with `0 ≤ ξₙ(0)` and `ξₙ(1) ≤ M` has a subsequence
converging in `d_{M₁′}` to a path of `𝔻[0,1]`. -/
theorem monotone_M1_subseq (u : ℕ → DPath 1) (M : ℝ) (hmono : ∀ n, MonotoneOn (u n) (Icc 0 1))
    (h0 : ∀ n, 0 ≤ u n 0) (hM : ∀ n, u n 1 ≤ M) :
    ∃ ζ : DPath 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => dM1 (u (φ n)) ζ) atTop (𝓝 0) := by
  sorry

end ReflectedRWLDP.SamplePath
