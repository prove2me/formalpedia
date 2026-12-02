-- Prove2me | Theorems.hex_80.hex_96.Thm_ReflectedRWLDP_SamplePath_renewal_count_concentration
-- name    : ReflectedRWLDP.SamplePath.renewal_count_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:46.399208+00:00
-- url     : https://prove2.me/theorems/80967e4b-0908-59bf-bf5f-08e5d0c17a82
-- title:
--   Concentration of the renewal process $N(nt)$ at speed $n^\alpha$
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk driven by i.i.d. increments $U_1,U_2,\dots$ under the standing assumptions of the paper. Let $T_0=0<T_1<T_2<\cdots$ be its successive return times to $0$, and for $j\ge1$ put $\tau_j=T_j-T_{j-1}$ and $W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p$. The pairs $(\tau_j,W_j)$ are i.i.d. Let $N(t)=\sup\{j: T_j\le t\}$ be the associated renewal counting process, and let $\alpha=1/(1+p)$.
--
--   **Statement.** For every $t\ge0$ and $\varepsilon>0$,
--   $$
--   \limsup_{n\to\infty}\frac1{n^\alpha}\log P\Big(N(nt)\notin\Big[n\Big(\frac{t}{E\tau_1}-\varepsilon\Big),\ n\Big(\frac{t}{E\tau_1}+\varepsilon\Big)\Big]\Big)=-\infty .
--   $$
--
--   This is estimate (3.4) in the proof of Lemma 3.2. It says that the renewal process deviates linearly from its mean only with probability $e^{-cn}$, which is negligible at the Weibull speed $n^\alpha$. The paper derives it from Cramér's theorem for the light-tailed i.i.d. cycle lengths $\tau_j$.
--
--   **Formalization Note** Here $N(s)=N(\lfloor s\rfloor)$, $E\tau_1$ is the real value of the lower integral, $\log 0=-\infty$, and the limit superior is taken in the extended reals.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 11, estimate (3.4) in the proof of Lemma 3.2 (Cramer's theorem for tau_j)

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

/-- **Concentration of the renewal process** ((3.4), p. 11): for `t ≥ 0` and `ε > 0`, the probability
that `N(nt)` leaves `[n(t/Eτ₁ − ε), n(t/Eτ₁ + ε)]` decays faster than any `e^{−c n^α}`. -/
theorem renewal_count_concentration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ¬ ((n : ℝ) * (t / (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal - ε) ≤
            (Ncount (chain U ω) (n * t) : ℝ) ∧
          (Ncount (chain U ω) (n * t) : ℝ) ≤
            (n : ℝ) * (t / (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal + ε))}))
      atTop = ⊥ := by
  sorry

end ReflectedRWLDP.SamplePath
