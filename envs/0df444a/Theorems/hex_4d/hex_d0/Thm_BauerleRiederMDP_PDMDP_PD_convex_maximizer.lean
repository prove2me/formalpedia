-- Prove2me | Theorems.hex_4d.hex_d0.Thm_BauerleRiederMDP_PDMDP_PD_convex_maximizer
-- name    : BauerleRiederMDP.PDMDP.PD.convex_maximizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:20.375875+00:00
-- url     : https://prove2.me/theorems/4dd03163-c939-49b2-b91d-1df6a5516ef8
-- title:
--   Theorem 8.2.7, convex case: the barycenter of a relaxed maximizer is a nonrelaxed maximizer
-- statement:
--   Consider a Piecewise Deterministic Markov Decision Model with a continuous upper bounding function $b$ satisfying the continuity and compactness assumptions. Suppose $U$ is (embedded as) a convex set, the drift $\mu(x,u)$ is continuous and affine in $u$, and
--   $$
--   u\ \mapsto\ r(x,u)+\lambda\int J^{rel}_\infty(z)\,Q(dz\mid x,u)
--   $$
--   is concave on $U$ for every $x$. Let $J=J^{rel}_\infty$ be upper semicontinuous with $J\in\mathbb B_b^+$, and let $f^{rel}$ be a relaxed decision rule with $J(x)\le (LJ)(x,f^{rel}(x))$ for all $x$. Then the decision rule $f(t,x)=\int_U u\,f^{rel}(t,x;du)$ (the barycenter) is a nonrelaxed maximizer of $J$:
--   $$
--   J(x)\le (LJ)\bigl(x,f(x)\bigr)\qquad(x\in E).
--   $$
--
--   Linearity of the drift gives $\varphi^{\alpha}=\varphi^{\bar\alpha}$ for the averaged control $\bar\alpha_t=\int u\,\alpha_t(du)$, and concavity gives the comparison of the rewards along this common flow.
--
--   **Formalization Note** $U$ is embedded into a locally convex Hausdorff space $V$ by $\iota$ with convex image (`Model.ConvexLinearConcave`); the barycenter is the point whose image has the same values under all continuous linear functionals.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), Theorem 8.2.7 and its proof, case U convex, μ linear in u, concave objective, pp.253–254 (PDF 264–265); Bäuerle & Rieder, Optimal control of piecewise deterministic Markov processes with finite time horizon (2010), https://publikationen.bibliothek.kit.edu/1000032908, proof of Theorem 3 b)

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

theorem convex_maximizer {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] (ι : U → V)
    (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b)
    (hconv : M.ConvexLinearConcave ι) (J : E → EReal) (hJ : J ∈ IBbPlus b)
    (hJu : UpperSemicontinuous J) (hJeq : ∀ x, M.JinfRelaxed x = J x)
    (frel : RelaxedDecisionRule E U) (hfrel : ∀ x, J x ≤ M.relaxedStage.L J x (frel.control x)) :
    ∃ f : DecisionRule E U, ∀ x, J x ≤ M.stage.L J x (f.control x) := by sorry

end BauerleRiederMDP.PDMDP.PD
