-- Prove2me | Theorems.hex_d7.hex_65.Thm_OAI_ArnoldCounterexample_Construction_fixed_zero_coordinate
-- name    : OAI.ArnoldCounterexample.Construction.fixed_zero_coordinate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:39:16.242451+00:00
-- url     : https://prove2.me/theorems/d765b0d1-8084-4982-836d-3fd95ffd95ba
-- title:
--   Fixed points of the counterexample map lie on the hyperplane $z_0=0$
-- statement:
--   On $\mathbb{C}^5$ write $q(z)=\sum_jz_j^2$ and $|z|^2=\sum_j|z_j|^2$. The unit quadric is $S=\{z:|z|^2=1,\ q(z)=0\}$, and $Q_3=S/U(1)$. Let $\varphi:Q_3\to Q_3$ be the counterexample map, $\varphi([z])=[F(1,z)]$. Here $F(1,\cdot)=\iota\circ F_{\mathrm{mid}}(1,\cdot)$ is the coordinate involution $\iota(z)=(z_0,-z_1,\dots,-z_4)$ after one implicit-midpoint step $F_{\mathrm{mid}}(1,z)=2c-z$. The centre $c$ solves $c=z+\varepsilon X(c)$, where $X$ is the compactly supported field agreeing with $Y$ for $|c|^2<4$, and $\varepsilon>0$ is the small step size.
--
--   If $z\in S$ and $\varphi([z])=[z]$, then
--   $$
--   z_0=0 .
--   $$
--
--   All fixed points of $\varphi$ therefore lie on the quadric $\{z_0=0\}\cong S^2\times S^2$ fixed by the involution, where they can be compared with critical points of a function on $S^2\times S^2$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/Arnold/FixedPoints.lean#L21-L43

import Mathlib
import Definitions.hex_58.hex_43.Def_ArnoldCounterexample
import Definitions.hex_a3.hex_bf.Def_OAI_Geometry_Arnold_Involution
import Definitions.hex_e6.hex_c8.Def_OAI_Geometry_Arnold_Projective
import Definitions.hex_b8.hex_20.Def_OAI_Geometry_Arnold_Rotation
import Definitions.hex_cb.hex_e5.Def_OAI_Geometry_Arnold_Tangent
import Definitions.hex_bd.hex_03.Def_OAI_Geometry_Arnold_Haar
import Definitions.hex_e1.hex_22.Def_OAI_Geometry_Arnold_Differentiation
import Definitions.hex_f9.hex_b6.Def_OAI_Geometry_Arnold_Orbit
import Definitions.hex_8e.hex_3a.Def_OAI_Geometry_Arnold_Symplectic
import Definitions.hex_4d.hex_93.Def_OAI_Geometry_Arnold_Coordinates
import Definitions.hex_aa.hex_25.Def_OAI_Geometry_Arnold_Extension
import Definitions.hex_47.hex_bf.Def_OAI_Geometry_Arnold_Deformation
import Definitions.hex_86.hex_ea.Def_OAI_Geometry_Arnold_Exterior
import Definitions.hex_df.hex_72.Def_OAI_Geometry_Arnold_Homotopy
import Definitions.hex_5e.hex_92.Def_OAI_Geometry_Arnold_Volume
import Definitions.hex_6a.hex_de.Def_OAI_Geometry_Arnold_Obstruction
import Definitions.hex_da.hex_ad.Def_OAI_Geometry_Arnold_ThreePoints
import Definitions.hex_fe.hex_79.Def_OAI_Geometry_Arnold_Factors
import Definitions.hex_fa.hex_30.Def_OAI_Geometry_Arnold_Field
import Definitions.hex_c1.hex_ee.Def_OAI_Geometry_Arnold_CompactField
import Definitions.hex_dd.hex_bb.Def_OAI_Geometry_Arnold_Midpoint
import Definitions.hex_14.hex_b2.Def_OAI_Geometry_Arnold_MidpointGeometry
import Definitions.hex_79.hex_e5.Def_OAI_Geometry_Arnold_Parameter
import Definitions.hex_bf.hex_f0.Def_OAI_Geometry_Arnold_Quotient
import Definitions.hex_a9.hex_46.Def_OAI_Geometry_Arnold_Hamiltonian

open OAI OAI.ArnoldCounterexample OAI.ArnoldCounterexample.Construction
open scoped BigOperators ContDiff
open scoped Topology NNReal
open Set Filter
open ArnoldCounterexample.Quadric ArnoldCounterexample.Field ArnoldCounterexample.Factors
open ArnoldCounterexample.ThreePoints
open scoped ContDiff Topology Matrix
open Set Filter

theorem OAI.ArnoldCounterexample.Construction.fixed_zero_coordinate (z : UnitQuadric) (hz : mainEquiv (project z) = project z) :
    (z:CV) 0 = 0 := by sorry
