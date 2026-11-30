-- Prove2me | Theorems.hex_cb.hex_60.Thm_BramsonQueueing_Fluid_Aux_drift_of_fluid_limits_stable
-- name    : BramsonQueueing.Fluid.Aux.drift_of_fluid_limits_stable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:23.216074+00:00
-- url     : https://prove2.me/theorems/cb60a0ed-a369-4857-a09f-5df9835454bf
-- title:
--   Multiplicative drift from stable fluid limits
-- statement:
--   If the family of fluid limits of an HL queueing network is stable, then there are $c>0$, $\varepsilon\in(0,1)$ and $\kappa_0>0$ such that, with $m(x)=\max(|x|,\kappa_0)$,
--   $$\mathbb E_x|X(t)|\le(1-\varepsilon)\,m(x)\qquad\text{for every state }x\text{ and every } t\in[c\,m(x),\,2c\,m(x)].$$
--
--   Here $|x|=|z|+|u|+|v|$ is the size of a state. This is the multiplicative drift (4.28) established in the proof of Theorem 4.16 of Bramson's *Stability of Queueing Networks* (via (4.98)–(4.111)), stated uniformly over a time window and over states of size at most $\kappa_0$.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, proof of Thm 4.16, eqs. (4.98)-(4.111), pp. 122-124

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.drift_of_fluid_limits_stable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (h : FluidLimitsStable n) :
    ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (n.size x : ℝ) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (n.size x : ℝ) κ₀) →
      ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) ≤
        ENNReal.ofReal ((1 - ε) * max (n.size x : ℝ) κ₀) := by sorry

end BramsonQueueing.Fluid
