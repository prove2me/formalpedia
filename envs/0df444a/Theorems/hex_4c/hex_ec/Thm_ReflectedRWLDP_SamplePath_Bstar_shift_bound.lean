-- Prove2me | Theorems.hex_4c.hex_ec.Thm_ReflectedRWLDP_SamplePath_Bstar_shift_bound
-- name    : ReflectedRWLDP.SamplePath.Bstar_shift_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:32:59.64705+00:00
-- url     : https://prove2.me/theorems/4cecafc9-02c5-5754-a1e9-a20333b88128
-- title:
--   Shift bound for $B^*$: $B^*_x\le B^*_y+L(y-x)$
-- statement:
--   Let $U$ be the generic increment of the random walk, with mean $\mu=E(U)<0$, cumulant generating function $\Lambda(\theta)=\log E(e^{\theta U})$, Legendre transform $\Lambda^*$, and $\theta_+>0>\theta_-$ as in Assumption 2.1. For $p>0$ let $\bar y=(|\mu|(p+1))^{\alpha}$ with $\alpha=1/(1+p)$. For $y\ge0$, $\mathcal B_y$ is the set of paths $\xi$ of bounded variation on $[0,\infty)$ with $\xi(0)=y$ and $\int_0^{\mathcal T(\xi)}\Psi(\xi)(s)^p\,ds\ge1$, where $\Psi$ is the reflection map and $\mathcal T(\xi)$ is the first return time of $\Psi(\xi)$ to $0$. The cost is
--   $$
--   I_y(\xi)=\int_0^{\mathcal T(\xi)}\Lambda^*\bigl(\dot\xi^{(a)}(s)\bigr)\,ds+\theta_+\,\xi^{(u)}(\mathcal T(\xi))+|\theta_-|\,\xi^{(d)}(\mathcal T(\xi)),
--   $$
--   and $B^*_y=\inf_{\xi\in\mathcal B_y}I_y(\xi)$ is the optimal value of problem $(\mathcal B_y)$ (p. 6).
--
--   **Statement.** There is a constant $L\ge0$ such that for all $0\le x\le y$,
--   $$
--   B^*_x\le B^*_y+L\,(y-x).
--   $$
--
--   This is the key estimate in the proof of Proposition 4.1 (ii). A path from $x$ first climbs linearly to $y$ and then follows a near-optimal path for $y$, and the climb costs at most $L(y-x)$. Together with the monotonicity of Proposition 4.1 (i), it gives Lipschitz continuity of $y\mapsto B^*_y$ on $[0,\bar y]$.
--
--   **Formalization Note** The paper climbs with slope $1$ and takes $L=\Lambda^*(1)$, which may be infinite when $U$ is bounded above by a number less than $1$. The statement here only asserts the existence of a finite $L$; one may climb at any slope $c>0$ with $P(U\ge c)>0$, which exists by Assumption 2.3, and take $L=\Lambda^*(c)/c$.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 27, proof of Proposition 4.1 (ii): 'it is enough to show that if 0 ≤ x < y, then B*_x ≤ B*_y + (y−x)Λ*(1)'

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

/-- The key estimate of Proposition 4.1 (ii) (proof p. 27): there is `L ≥ 0` with
`B*_x ≤ B*_y + L (y − x)` for all `0 ≤ x ≤ y`. -/
theorem Bstar_shift_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    ∃ L : NNReal, ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      Bstar P U p x ≤ Bstar P U p y + ENNReal.ofReal (L * (y - x)) := by
  sorry

end ReflectedRWLDP.SamplePath
