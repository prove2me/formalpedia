-- Prove2me | Theorems.hex_b2.hex_07.Thm_OAI_ProjectionMoments_sphere_cap_lower
-- name    : OAI.ProjectionMoments.sphere_cap_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:08:59.714368+00:00
-- url     : https://prove2.me/theorems/b207613c-a737-4d3d-8d1a-b54ea320d580
-- title:
--   Lower bound for the surface measure of spherical caps
-- statement:
--   Let $E$ be a nontrivial finite-dimensional real inner product space of dimension $n$, and let $\sigma$ be the normalized surface measure on its unit sphere. For every unit vector $c$ and every $0<r\le2$,
--   $$
--   r^{\,n-1}\le16^n\,\sigma\bigl(\bar B(c,r)\bigr).
--   $$
--
--   So a cap of radius $r$ carries surface measure at least $16^{-n}r^{n-1}$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/ProjectionMoments/Caps.lean#L184-L209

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

open OAI OAI.ProjectionMoments
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem OAI.ProjectionMoments.sphere_cap_lower [Nontrivial E] {c : E} (hc : ‖c‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ENNReal.ofReal (r^(Module.finrank ℝ E-1)) ≤
      ENNReal.ofReal ((16:ℝ)^Module.finrank ℝ E) *
        NoiselessRegression.ambientSphereLaw (Metric.closedBall c r) := by sorry
