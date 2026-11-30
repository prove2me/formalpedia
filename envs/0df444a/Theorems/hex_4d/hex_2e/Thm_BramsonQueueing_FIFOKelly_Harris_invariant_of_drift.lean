-- Prove2me | Theorems.hex_4d.hex_2e.Thm_BramsonQueueing_FIFOKelly_Harris_invariant_of_drift
-- name    : BramsonQueueing.FIFOKelly.Harris.invariant_of_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:39:24.48941+00:00
-- url     : https://prove2.me/theorems/4d2e4361-ff46-5c4c-9a85-8ccdd3ffc1fb
-- title:
--   Multiplicative Foster drift with petite sublevel sets gives an invariant probability measure
-- statement:
--   Let $(X(t))_{t\ge0}$ be a continuous-time Markov family on a Borel metric space $S$ with transition kernels $P^t(x,\cdot)$, and let $V:S\to[0,\infty)$ be a norm-like function. Assume:
--
--   1. every sublevel set $A_\kappa=\{x:V(x)\le\kappa\}$, $\kappa>0$, is **petite**: for some probability measure $a$ on $[0,\infty)$ with $a(\{0\})=0$ and some nonzero measure $\nu$, $\nu(B)\le\int P^t(x,B)\,a(dt)$ for all $x\in A_\kappa$ and measurable $B$;
--   2. a linear moment bound: for some $b\ge0$ and all $x$, $t$,
--   $$\int V\,dP^t(x,\cdot)\le V(x)+b(t+1);$$
--   3. a multiplicative Foster drift: for some $c>0$, $\varepsilon\in(0,1)$, $\kappa_0>0$, writing $m(x)=\max(V(x),\kappa_0)$,
--   $$\int V\,dP^t(x,\cdot)\le(1-\varepsilon)\,m(x)\qquad\text{whenever } c\,m(x)\le t\le 2c\,m(x).$$
--
--   Then the process has an invariant probability measure $\pi$: $\pi(B)=\int P^t(x,B)\,\pi(dx)$ for all $t\ge0$ and measurable $B$.
--
--   This is the stationary-measure half of the Multiplicative Foster Criterion (Proposition 4.6 together with Theorem 4.1(b)), in the form used to prove Theorem 4.16 and Theorem 5.9.
--
--   **Formalization Note** The sampling measure $a$ is arbitrary, possibly with infinite mean; the drift is required on a time window rather than at a single time.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.1-4.2: Theorem 4.1(b) and Proposition 4.6 (Multiplicative Foster's Criterion), printed pp. 89, 94 (PDF 97, 102)

import Definitions.hex_96.hex_e7.Def_BramsonQueueing_FIFOKelly_Markov

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set
open scoped ENNReal NNReal

theorem Harris.invariant_of_drift {S Ω : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) (V : S → ℝ)
    (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite F {x | V x ≤ κ})
    (hmom : ∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal (V x + b * ((t : ℝ) + 1)))
    (hdrift : ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀)) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧
      ∀ t B, MeasurableSet B → π B = ∫⁻ x, F.transition t x B ∂π := by sorry

end BramsonQueueing.FIFOKelly
