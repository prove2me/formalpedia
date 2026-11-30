-- Prove2me | Theorems.hex_93.hex_26.Thm_BramsonQueueing_Fluid_Aux_harris_invariant_of_drift
-- name    : BramsonQueueing.Fluid.Aux.harris_invariant_of_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:29.908172+00:00
-- url     : https://prove2.me/theorems/932690c7-2561-49c7-9cc7-95fdcef763b4
-- title:
--   Invariant probability from multiplicative drift
-- statement:
--   Let $X$ be a right-continuous strong Markov process on a locally compact separable metric space $S$, with transition kernels $P^t(x,\cdot)$, and suppose that all initial states use one common probability measure $\mu$ on the sample space. Let $V:S\to[0,\infty)$ and assume:
--
--   1. every sublevel set $\{x : V(x)\le\kappa\}$, $\kappa>0$, is petite;
--   2. (linear moment bound) there is $b\ge0$ with
--   $$\int V\,dP^t(x,\cdot)\le V(x)+b(t+1)\qquad\text{for all }x\in S,\ t\ge0;$$
--   3. (multiplicative drift) there are $c>0$, $\varepsilon\in(0,1)$ and $\kappa_0>0$ such that, writing $m(x)=\max(V(x),\kappa_0)$,
--   $$\int V\,dP^t(x,\cdot)\le(1-\varepsilon)\,m(x)\qquad\text{whenever } c\,m(x)\le t\le 2c\,m(x).$$
--
--   Then $X$ has an invariant probability measure $\pi$: $\pi(A)=\int P^t(x,A)\,\pi(dx)$ for all $t\ge0$ and measurable $A$.
--
--   This is the invariant-measure half of the Multiplicative Foster Criterion (Bramson, Proposition 4.6) in the form produced by the fluid-limit argument of Theorem 4.16, and supplies the positive part of positive Harris recurrence.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, Prop. 4.6 (p. 94) and proof of Thm 4.16 (pp. 122-124)

import Definitions.hex_9b.hex_ec.Def_BramsonQueueing_Fluid_MarkovProcess

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.harris_invariant_of_drift {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (p : MarkovProcess S Ω) (μ : Measure Ω) (hμ : ∀ x, p.law x = μ)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite p {x | V x ≤ κ})
    (hmom : (∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (V y) ∂(p.transition t x) ≤ ENNReal.ofReal (V x + b * ((t : ℝ) + 1))))
    (hdrift : (∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(p.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ Invariant p π := by sorry

end BramsonQueueing.Fluid
