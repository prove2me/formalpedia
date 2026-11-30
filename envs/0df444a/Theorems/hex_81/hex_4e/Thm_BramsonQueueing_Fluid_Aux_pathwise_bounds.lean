-- Prove2me | Theorems.hex_81.hex_4e.Thm_BramsonQueueing_Fluid_Aux_pathwise_bounds
-- name    : BramsonQueueing.Fluid.Aux.pathwise_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:39.589413+00:00
-- url     : https://prove2.me/theorems/814e55f7-209f-4258-ba53-77ab901de032
-- title:
--   Pathwise bounds on queue mass and residual times
-- statement:
--   Consider an HL queueing network, a primitive realization $\omega$ in the strong-law event $G$, an initial state $x=(z,u,v)$ and a time $t\ge0$. Write $\Sigma_k(n)=\sum_{i<n}\xi_k(i)$ and $\Gamma_k(n)=\sum_{i<n}\gamma_k(i)$ for the partial sums of fresh interarrival and service times. Then:
--
--   1. the number of jobs satisfies
--   $$|Z^x(t)|\le |z|+\sum_{k\in\mathcal A}\sup\{n+1:\Sigma_k(n)\le t\};$$
--   2. for every external class $k$, the residual interarrival time satisfies
--   $$U^x_k(t)\le (u_k-t)^+ + \max\{\xi_k(n):\Sigma_k(n)\le t\};$$
--   3. $U^x_k(t)=0$ for every non-external class $k$;
--   4. for every class $k$, the residual service time satisfies
--   $$V^x_k(t)\le v_k\,\mathbf 1\{D^x_k(t)=0\} + \max\{\gamma_k(n):\Gamma_k(n)\le t\}.$$
--
--   Suprema are taken in $[0,\infty]$. These pathwise bounds underlie (4.90), (4.94) and (4.96) in the proofs of Propositions 4.14 and 4.15 of Bramson's *Stability of Queueing Networks*.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, eqs. (4.90), (4.94), (4.96), pp. 118-120

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.pathwise_bounds {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) (ω : Ω)
    (hω : PrimitiveGood n.primitives ω) (x : S) (t : ℝ≥0) :
    ((n.zMass (n.process.X x t ω) : ℝ≥0∞) ≤ (n.zMass x : ℝ≥0∞) +
      ∑ k : {k : Fin K // k ∈ d.external},
        ⨆ m : ℕ, ⨆ (_ : renewalSum (n.primitives.xi k) m ω ≤ t), ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ k : {k : Fin K // k ∈ d.external},
      ((n.states.coordinates (n.process.X x t ω)).1.u k : ℝ≥0∞) ≤
        (((n.states.coordinates x).1.u k - t : ℝ≥0) : ℝ≥0∞) +
        ⨆ m : ℕ, ⨆ (_ : renewalSum (n.primitives.xi k) m ω ≤ t),
          ((n.primitives.xi k).beta m ω : ℝ≥0∞)) ∧
    (∀ k : {k : Fin K // k ∉ d.external},
      (n.states.coordinates (n.process.X x t ω)).1.u k = 0) ∧
    (∀ k : Fin K,
      ((n.states.coordinates (n.process.X x t ω)).1.v k : ℝ≥0∞) ≤
        (if (n.path x ω).D t k = 0 then ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0) +
        ⨆ m : ℕ, ⨆ (_ : renewalSum (n.primitives.gamma k) m ω ≤ t),
          ((n.primitives.gamma k).beta m ω : ℝ≥0∞)) := by sorry

end BramsonQueueing.Fluid
