-- Prove2me | Theorems.hex_9d.hex_51.Thm_OAI_ProjectionMoments_normalizedDensity_unitBall
-- name    : OAI.ProjectionMoments.normalizedDensity_unitBall
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:15:14.786097+00:00
-- url     : https://prove2.me/theorems/9d51a905-0d95-48e5-81e4-90b2b73122c5
-- title:
--   The normalized density is a density for the unit ball law
-- statement:
--   For Gaussian rows $X=(X_1,\dots,X_k)$ in $E$ and an orthonormal $k$-frame $u$, let $\mathrm{polar}_u(X)$ be the polar normalization of $X$ (with fallback $u$ when the rows are dependent). The normalized density is $g(X,y)=V_k\,f_\nu(\mathrm{polar}_u(X),y)$, where $V_k$ is the volume of the closed unit ball of $\mathbb R^k$ and $f_\nu(A,\cdot)$ is the lower density of the projection $x\mapsto(\langle x,A_i\rangle)_i$ of $\nu$. The unit ball law $\beta_k$ is Lebesgue measure on the closed unit ball divided by $V_k$. Let $\nu$ be a finite measure on $E$ supported in the closed unit ball, $u$ an orthonormal $k$-frame, and $X$ such that the projection of $\nu$ onto the rows $\mathrm{polar}_u(X)$ is absolutely continuous. Then
--   $$
--   g(X,\cdot)\,\beta_k=\bigl(y\mapsto(\langle y,\mathrm{polar}_u(X)_i\rangle)_i\bigr)_*\nu .
--   $$
--
--   So $g(X,\cdot)$ is the density of the projected law with respect to the unit ball law.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/ProjectionMoments/CapDuality.lean#L44-L59

import Mathlib
import Definitions.hex_14.hex_c4.Def_ProjectionMoments
import Definitions.hex_c6.hex_d9.Def_OAI_Probability_GaussianRegression_Model
import Definitions.hex_af.hex_0d.Def_OAI_Probability_GaussianRegression_Nets__ProjectionMoments
import Definitions.hex_2d.hex_2d.Def_OAI_Probability_GaussianRegression_Gram__ProjectionMoments
import Definitions.hex_15.hex_f1.Def_OAI_Probability_GaussianRegression_ReplicaMoments__ProjectionMoments
import Definitions.hex_dd.hex_73.Def_OAI_Probability_GaussianRegression_Smoothing__ProjectionMoments
import Definitions.hex_4c.hex_f6.Def_OAI_Probability_GaussianRegression_Projection__ProjectionMoments
import Definitions.hex_94.hex_84.Def_OAI_Probability_GaussianRegression_Support__ProjectionMoments
import Definitions.hex_2f.hex_2b.Def_OAI_Probability_GaussianRegression_Blocks__ProjectionMoments
import Definitions.hex_b8.hex_1b.Def_OAI_Probability_GaussianRegression_Sphere__ProjectionMoments
import Definitions.hex_2b.hex_d9.Def_OAI_Probability_GaussianRegression_Stream__ProjectionMoments
import Definitions.hex_f6.hex_db.Def_OAI_Probability_GaussianRegression_Caps__ProjectionMoments
import Definitions.hex_bd.hex_56.Def_OAI_Probability_GaussianRegression_Execution__ProjectionMoments
import Definitions.hex_ba.hex_20.Def_OAI_Probability_GaussianRegression_Rotational__ProjectionMoments
import Definitions.hex_57.hex_1d.Def_OAI_Probability_ProjectionMoments_Graph
import Definitions.hex_6b.hex_32.Def_OAI_Probability_ProjectionMoments_Frames
import Definitions.hex_47.hex_b0.Def_OAI_Probability_ProjectionMoments_SphereDensity
import Definitions.hex_7d.hex_e1.Def_OAI_Probability_ProjectionMoments_FrameMoments
import Definitions.hex_fb.hex_c4.Def_OAI_Probability_ProjectionMoments_RieszPotential
import Definitions.hex_c8.hex_6f.Def_OAI_Probability_ProjectionMoments_Polar
import Definitions.hex_a5.hex_6f.Def_OAI_Probability_ProjectionMoments_BallMoments
import Definitions.hex_87.hex_f4.Def_OAI_Probability_ProjectionMoments_CapTests
import Definitions.hex_bc.hex_ba.Def_OAI_Probability_ProjectionMoments_CapDuality

open OAI OAI.ProjectionMoments
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace Matrix
open MeasureTheory
open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem OAI.ProjectionMoments.normalizedDensity_unitBall (ν : Measure E) [IsFiniteMeasure ν] {k : ℕ}
    {u : Fin k → E} (hu : Orthonormal ℝ u) (hs : ν.support ⊆ Metric.closedBall 0 1)
    (X : Fin k → E) (hac : ν.map (rowMap (polarRows u X)) ≪ (volume : Measure (Label k))) :
    (unitBallLaw k).withDensity (fun y => normalizedDensity ν k u (X,y)) =
      ν.map (rowMap (polarRows u X)) := by sorry
