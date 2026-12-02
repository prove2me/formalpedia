-- Prove2me | Theorems.hex_50.hex_ba.Thm_ReflectedRWLDP_SamplePath_sum_LDP_upper
-- name    : ReflectedRWLDP.SamplePath.sum_LDP_upper
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:51.779967+00:00
-- url     : https://prove2.me/theorems/50ba4c76-9a65-5ef5-af75-b8d7c9b53d36
-- title:
--   Upper bound of the LDP of $\bar Z_n+\bar S_n$ in $(\mathbb D[0,1],d_{M_1'})$
-- statement:
--   This is the upper-bound half of the sample-path LDP of $\bar Z_n+\bar S_n$ in the proof of Theorem 2.1 of Bazhba, Blanchet, Rhee and Zwart (p. 17).
--
--   Let $X$ be the reflected random walk under the standing assumptions, with $\alpha=1/(1+p)$, busy-period areas $W_j$ and number of returns $N(m)$. Set
--   $$\bar Z_n(t)=\frac1n\sum_{j=1}^{N(\lfloor nt\rfloor)}W_j,\qquad \bar S_n=\frac1nV_n\mathbb 1_{\{1\}},$$
--   where $V_n$ is the area of the busy period straddling $n$. For every $M_1'$-closed set $F\subseteq\mathbb D[0,1]$,
--   $$\limsup_{n\to\infty}\frac{1}{n^\alpha}\log\mathbf P(\bar Z_n+\bar S_n\in F)\le-\inf_{\xi\in F}I_Y(\xi).$$
--   Here $I_Y(\xi)=\mathcal B_0^*\sum_{t:\,\xi(t)\ne\xi(t-)}(\xi(t)-\xi(t-))^\alpha$ for $\xi\in\mathbb D^{(\lambda)}[0,1]$ (with $\xi(0-)=0$), and $I_Y(\xi)=\infty$ otherwise.
--
--   Together with the matching lower bound, this is the LDP for $\bar Z_n+\bar S_n$. Lemma 3.8 (exponential equivalence with $\bar Y_n$) then transfers it to $\bar Y_n$, which gives Theorem 2.1.
--
--   **Formalization Note** Probabilities of events $\{\bar Z_n+\bar S_n\in F\}$ are taken with the outer measure.
-- source:
--   Bazhba–Blanchet–Rhee–Zwart, Sample-path large deviations for unbounded additive functionals of the reflected random walk, arXiv:2003.14381v3, proof of Theorem 2.1 (p. 17), combining Lemma 3.1 (p. 9) and Lemma 3.3 (p. 12); rates (2.1), (3.1), (3.7)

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

/-- Upper bound of the LDP of `Z̄_n + S̄_n` (proof of Theorem 2.1, p. 17): for every `M₁′`-closed
`F ⊆ 𝔻[0,1]`, `limsup_n n^{−α} log P(Z̄_n + S̄_n ∈ F) ≤ −inf_{ξ ∈ F} I_Y(ξ)`. -/
theorem sum_LDP_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (F : Set (DPath 1)) (hF : MFGLimit.LDP.IsClosedD dM1 F) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | Zbar U p n ω + Sbar U p n ω ∈ F})) atTop ≤
      -(((⨅ ξ ∈ F, rateY P U p ξ : ℝ≥0∞)) : EReal) := by sorry

end ReflectedRWLDP.SamplePath
