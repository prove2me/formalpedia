-- Prove2me | Theorems.hex_ac.hex_81.Thm_BauerleRiederMDP_PDMDP_PD_relaxed_selection
-- name    : BauerleRiederMDP.PDMDP.PD.relaxed_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:13.337083+00:00
-- url     : https://prove2.me/theorems/ac81d214-633a-41a5-9ed5-8d579b7c914e
-- title:
--   Measurable selection of maximizers over the relaxed controls
-- statement:
--   Let $U$ be a nonempty compact metrizable space and let $R=\{\alpha:\mathbb R_+\to\mathbb P(U)\text{ measurable}\}$ be the space of relaxed controls with the Young topology. Let $S$ be a topological space with a countably generated $\sigma$-algebra containing the open sets, and let $g:S\times R\to[-\infty,\infty]$ be upper semicontinuous. Then there is a relaxed decision rule $f$, i.e. a Markov kernel $f(t,x;du)$ from $\mathbb R_+\times S$ to $U$, such that the relaxed control $f(x)=f(\cdot,x;\cdot)$ is a maximum point of $g(x,\cdot)$ for every $x$:
--   $$
--   g\bigl(x,f(x)\bigr)=\sup_{\alpha\in R}g(x,\alpha)\qquad(x\in S).
--   $$
--
--   This provides the measurable maximizers needed to obtain an optimal stationary relaxed policy in Theorem 8.2.6. The proof uses that $R$ is compact and metrizable in the Young topology.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), proof of Theorem 8.2.6 (application of Theorem 7.2.1: existence of maximizers), p.253; Remark 8.2.3 (R compact in the Young topology); Bäuerle & Rieder, Optimal control of piecewise deterministic Markov processes with finite time horizon (2010), https://publikationen.bibliothek.kit.edu/1000032908, Remark 2 and Theorem 2

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)

namespace BauerleRiederMDP.PDMDP.PD

theorem relaxed_selection {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace.MetrizableSpace U] [BorelSpace U] [Nonempty U] {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (g : S × RelaxedControl U → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : RelaxedDecisionRule S U, ∀ x, g (x, f.control x) = ⨆ α, g (x, α) := by sorry

end BauerleRiederMDP.PDMDP.PD
