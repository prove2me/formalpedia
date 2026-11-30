-- Prove2me | Theorems.hex_96.hex_d4.Thm_BramsonQueueing_Fluid_Aux_initial_service_cleared
-- name    : BramsonQueueing.Fluid.Aux.initial_service_cleared
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:32.552053+00:00
-- url     : https://prove2.me/theorems/96d44a45-e8aa-579b-a555-1bba27e0f774
-- title:
--   Initial head jobs depart within linear time
-- statement:
--   For a subcritical HL queueing network there is a constant $c_1\ge1$ with the following property. For every primitive realization $\omega$ in the strong-law event $G$ there is $R_0$ such that for every $R\ge R_0$, every initial state $x$ with $|x|\le R$ and every class $k$ that is nonempty at time $0$,
--   $$D^x_k(c_1R)\ge 1,$$
--   that is, the job initially at the head of class $k$ (with its initial residual service time) has departed by time $c_1R$.
--
--   This is the step "$\sigma^x_k\le c|x|$ for large $|x|$" in the proof of (4.91) and (4.93) of Proposition 4.15 in Bramson's *Stability of Queueing Networks*, stated uniformly over all states of size at most $R$.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, proof of Prop. 4.15, eq. (4.97) and following, p. 120

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.initial_service_cleared {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (hsub : Subcritical d) :
    ∃ c₁ : ℝ≥0, 1 ≤ c₁ ∧ ∀ ω, PrimitiveGood n.primitives ω → ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, ∀ x,
      n.size x ≤ R → ∀ k, 0 < queueCount (n.states.coordinates x).1 k →
        (1 : ℝ) ≤ (n.path x ω).D (c₁ * R) k := by sorry

end BramsonQueueing.Fluid
