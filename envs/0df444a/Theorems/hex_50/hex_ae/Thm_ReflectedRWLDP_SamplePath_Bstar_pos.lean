-- Prove2me | Theorems.hex_50.hex_ae.Thm_ReflectedRWLDP_SamplePath_Bstar_pos
-- name    : ReflectedRWLDP.SamplePath.Bstar_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:33:00.848584+00:00
-- url     : https://prove2.me/theorems/50ae5fa7-b9c5-5e1e-b6d6-5ef21b7d6d33
-- title:
--   Proposition 4.1 (iii): $B^*_y>0$ for $y\in[0,\bar y)$
-- statement:
--   Let $U$ be the generic increment of the random walk, with mean $\mu=E(U)<0$, cumulant generating function $\Lambda(\theta)=\log E(e^{\theta U})$, Legendre transform $\Lambda^*$, and $\theta_+>0>\theta_-$ as in Assumption 2.1. For $p>0$ let $\bar y=(|\mu|(p+1))^{\alpha}$ with $\alpha=1/(1+p)$. For $y\ge0$, $\mathcal B_y$ is the set of paths $\xi$ of bounded variation on $[0,\infty)$ with $\xi(0)=y$ and $\int_0^{\mathcal T(\xi)}\Psi(\xi)(s)^p\,ds\ge1$, where $\Psi$ is the reflection map and $\mathcal T(\xi)$ is the first return time of $\Psi(\xi)$ to $0$. The cost is
--   $$
--   I_y(\xi)=\int_0^{\mathcal T(\xi)}\Lambda^*\bigl(\dot\xi^{(a)}(s)\bigr)\,ds+\theta_+\,\xi^{(u)}(\mathcal T(\xi))+|\theta_-|\,\xi^{(d)}(\mathcal T(\xi)),
--   $$
--   and $B^*_y=\inf_{\xi\in\mathcal B_y}I_y(\xi)$ is the optimal value of problem $(\mathcal B_y)$ (p. 6).
--
--   **Statement (Proposition 4.1 (iii), positivity).** For every $y\in[0,\bar y)$,
--   $$
--   B^*_y>0 .
--   $$
--
--   The threshold $\bar y$ is exactly the starting height from which the drift path $\bar y+\mu t$ alone already has area $1$. Below it, the path must climb against the drift, and $\Lambda^*$ vanishes only at $\mu$, so the climb has a strictly positive cost. In particular $B^*_0\in(0,\infty)$, which is all the sample-path LDP needs.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 19, Proposition 4.1 (iii); proof p. 28, Section 5.2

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

/-- **Proposition 4.1 (iii)**, positivity (proof p. 28): `B*_y > 0` for every `y ∈ [0, ȳ)`. -/
theorem Bstar_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (y : ℝ) (hy : y ∈ Ico 0 (ybar P U p)) : 0 < Bstar P U p y := by
  sorry

end ReflectedRWLDP.SamplePath
