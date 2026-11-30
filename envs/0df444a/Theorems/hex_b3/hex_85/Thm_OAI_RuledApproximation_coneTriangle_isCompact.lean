-- Prove2me | Theorems.hex_b3.hex_85.Thm_OAI_RuledApproximation_coneTriangle_isCompact
-- name    : OAI.RuledApproximation.coneTriangle_isCompact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T07:18:31.606748+00:00
-- url     : https://prove2.me/theorems/b385fd7f-f2d6-4fe1-94f7-c2ab08e4b88e
-- title:
--   The triangle $\{0\le z_1\le a,\ |z_0|\le z_1\}$ is compact
-- statement:
--   For a real number $a$ let
--
--   $$
--   T_a=\{(z_0,z_1)\in\mathbb{R}^2:\ 0\le z_1\le a,\ |z_0|\le z_1\}.
--   $$
--
--   For $a\ge0$ this is the closed isosceles right triangle with vertices $(0,0)$, $(-a,a)$ and $(a,a)$; for $a<0$ it is empty.
--
--   **Theorem.** For every real number $a$, the set $T_a$ is compact.
--
--   The triangles $T_a$ recur throughout the singular covering construction for the regular tetrahedron: $T_{1/2}$ is the limiting shape of the base domain of the two ruled families as the perturbation parameter tends to $0$, $T_2$ contains every such base domain, and the triangular tip cylinders are built over the triangles $T_{2d}$. Compactness supplies the measurability and finiteness of area needed to compute areas and integrals over these sets.
--
--   **Formalization Note** The set is `coneTriangle a` in `Plane`; no sign condition on $a$ is assumed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/RuledCovering/ConeVolume.lean#L16-L27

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
import Definitions.hex_5a.hex_af.Def_OAI_Geometry_RuledCovering_PlanarIntegration
import Definitions.hex_96.hex_e0.Def_OAI_Geometry_RuledCovering_ConeVolume

open OAI OAI.RuledApproximation
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

theorem OAI.RuledApproximation.coneTriangle_isCompact (a : ℝ) : IsCompact (coneTriangle a) := by sorry
