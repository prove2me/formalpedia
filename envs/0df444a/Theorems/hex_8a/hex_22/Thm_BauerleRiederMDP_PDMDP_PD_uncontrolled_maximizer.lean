-- Prove2me | Theorems.hex_8a.hex_22.Thm_BauerleRiederMDP_PDMDP_PD_uncontrolled_maximizer
-- name    : BauerleRiederMDP.PDMDP.PD.uncontrolled_maximizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:47:58.583172+00:00
-- url     : https://prove2.me/theorems/8a22f83f-fc24-452a-b044-d3aa1e19ca6e
-- title:
--   Theorem 8.2.7, uncontrolled flow: a nonrelaxed maximizer of a fixed point
-- statement:
--   Consider a Piecewise Deterministic Markov Decision Model with a continuous upper bounding function $b$ satisfying the continuity and compactness assumptions, and suppose the flow $\varphi^\alpha_t(x)$ does not depend on the control $\alpha\in A$. Let $J\in\mathbb B_b^+$ be upper semicontinuous with
--   $$
--   J=TJ,\qquad (TJ)(x)=\sup_{\alpha\in R}(LJ)(x,\alpha)
--   $$
--   for the relaxed embedded model. Then there is a (nonrelaxed) decision rule $f:E\to A$ that is a maximizer of $J$ in the embedded model with deterministic controls:
--   $$
--   J(x)\le (LJ)\bigl(x,f(x)\bigr)=r'(x,f(x))+\int J(z)\,Q'(dz\mid x,f(x))\qquad (x\in E).
--   $$
--
--   The maximizer is obtained by pointwise maximization along the common flow: $f(x)(t)=\tilde f(t,x)$ where $\tilde f(t,x)$ maximizes $u\mapsto r(\varphi_t(x),u)+\lambda\int J\,dQ(\cdot\mid\varphi_t(x),u)$.
--
--   **Formalization Note** A decision rule is the jointly measurable map $\tilde f:\mathbb R\times E\to U$; the inequality is stated for the embedded model `stage` with deterministic controls.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), Theorem 8.2.7 and its proof, case of an uncontrolled flow, pp.253–254 (PDF 264–265); Bäuerle & Rieder, Optimal control of piecewise deterministic Markov processes with finite time horizon (2010), https://publikationen.bibliothek.kit.edu/1000032908, proof of Theorem 3 a)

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

theorem uncontrolled_maximizer {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b)
    (hunc : M.UncontrolledFlow) (J : E → EReal) (hJ : J ∈ IBbPlus b)
    (hJu : UpperSemicontinuous J) (hJT : ∀ x, J x = M.relaxedStage.T J x) :
    ∃ f : DecisionRule E U, ∀ x, J x ≤ M.stage.L J x (f.control x) := by sorry

end BauerleRiederMDP.PDMDP.PD
