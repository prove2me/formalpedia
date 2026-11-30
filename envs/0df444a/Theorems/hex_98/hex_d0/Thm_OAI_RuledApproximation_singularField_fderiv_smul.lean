-- Prove2me | Theorems.hex_98.hex_d0.Thm_OAI_RuledApproximation_singularField_fderiv_smul
-- name    : OAI.RuledApproximation.singularField_fderiv_smul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T07:06:54.520561+00:00
-- url     : https://prove2.me/theorems/98d07b9c-8926-44d3-9e1b-c4888d5f9c5d
-- title:
--   The derivative of the singular model field is positively homogeneous of degree $p-2$
-- statement:
--   For a real parameter $p$, the *singular model field* $\varphi_p:\mathbb{R}^2\to\mathbb{R}^2$ is given, at points $z=(z_1,z_2)$ with $z_2>0$, by
--   $$\varphi_p(z)=\Bigl(\tfrac14\,(2z_2)^{p-1}\Bigl(p+(2-p)\frac{z_1^2}{z_2^2}\Bigr),\ \ (2z_2)^{p-2}\,z_1\Bigr),$$
--   where $(2z_2)^s$ is the real power of the positive number $2z_2$. Write $D\varphi_p(z)$ for its derivative (a linear map of $\mathbb{R}^2$) at $z$.
--
--   **Theorem.** For every real $p$, every $r>0$ and every $z\in\mathbb{R}^2$ with $z_2>0$,
--   $$D\varphi_p(rz)=r^{\,p-2}\,D\varphi_p(z).$$
--
--   Together with the homogeneity $\varphi_p(rz)=r^{p-1}\varphi_p(z)$ of the field itself, this scaling law controls the derivative uniformly on cones $\{|z_1|\le C z_2\}$ near the singular vertex: the size of $D\varphi_p$ is governed by $z_2^{\,p-2}$, which is what the hyperbolicity and smallness conditions of the covering argument need.
--
--   **Formalization Note** The field is `singularField p`; the Lean formula writes the constants as `(1/2)/2` and `b 1/(1/2)`, i.e. $\tfrac14$ and $2z_2$, and uses the real power `Real.rpow`. The coordinates $z_1,z_2$ are `z 0`, `z 1`. Outside the half-plane $z_2>0$ the Lean formula uses the conventions for powers of nonpositive numbers and division by zero, but no statement here depends on those values. The derivative is the Fréchet derivative `fderiv ℝ (singularField p)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/RuledCovering/SingularField.lean#L60-L74

import Mathlib
import Definitions.hex_15.hex_6b.Def_RuledCovering
import Definitions.hex_ec.hex_a2.Def_OAI_Geometry_RuledCovering_Projection
import Definitions.hex_fd.hex_6b.Def_OAI_Geometry_RuledCovering_Frames
import Definitions.hex_d9.hex_65.Def_OAI_Geometry_RuledCovering_OuterApproximation
import Definitions.hex_0e.hex_ca.Def_OAI_Geometry_RuledCovering_Lattice
import Definitions.hex_cc.hex_6d.Def_OAI_Geometry_RuledCovering_LocalApproximation
import Definitions.hex_7a.hex_b5.Def_OAI_Geometry_RuledCovering_HyperbolicLattice
import Definitions.hex_3d.hex_28.Def_OAI_Geometry_RuledCovering_HyperbolicCover
import Definitions.hex_f7.hex_04.Def_OAI_Geometry_RuledCovering_Isometries
import Definitions.hex_1a.hex_a2.Def_OAI_Geometry_RuledCovering_Hyperbolic
import Definitions.hex_33.hex_e9.Def_OAI_Geometry_RuledCovering_NilpotentLattice
import Definitions.hex_72.hex_47.Def_OAI_Geometry_RuledCovering_Nilpotent
import Definitions.hex_72.hex_cc.Def_OAI_Geometry_RuledCovering_SingularField

open OAI OAI.RuledApproximation
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

theorem OAI.RuledApproximation.singularField_fderiv_smul (p : ℝ) {r : ℝ} (hr : 0 < r) {z : Plane} (hz : 0 < z 1) :
    fderiv ℝ (singularField p) (r • z) = r^(p-2) • fderiv ℝ (singularField p) z := by sorry
