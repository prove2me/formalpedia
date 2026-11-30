-- Prove2me | Theorems.hex_4d.hex_ca.Thm_OAI_ArnoldCounterexample_Construction_core_otherVector
-- name    : OAI.ArnoldCounterexample.Construction.core_otherVector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:46:54.698806+00:00
-- url     : https://prove2.me/theorems/4dcaf4ca-eb5f-4aa2-84f8-066d2f342da8
-- title:
--   At the lifts $\zeta(\pm\sqrt3)$ the Hamiltonian field is the phase direction $-\tfrac{3r}{2}\,i\zeta$
-- statement:
--   On $\mathbb{C}^5$ write $q(z)=\sum_jz_j^2$ and $|z|^2=\sum_j|z_j|^2$. The unit quadric is $S=\{z:|z|^2=1,\ q(z)=0\}$, and $Q_3=S/U(1)$. Let $p_{ab}(z)=2\operatorname{Im}(\bar z_az_b)$, and let $L,R:\mathbb{C}^5\to\mathbb{R}^3$ be the sphere factors $L=(p_{12}+p_{34},p_{13}-p_{24},p_{14}+p_{23})$ and $R=(p_{12}-p_{34},p_{13}+p_{24},p_{14}-p_{23})$. Let $Y$ be the Hamiltonian vector field of the potential $K=L_0-R_2+b(|L|^2)\langle L,R\rangle$, where $b$ is smooth with $b(s)=s^{-1/2}$ for $s\in[\tfrac1{32},32]$.
--
--   For $r\in\mathbb{R}$ let $\zeta(r)=\bigl(0,\tfrac{1+r}4,\tfrac i2,\tfrac{1-r}4,-\tfrac i2\bigr)$. If $r^2=3$, then
--   $$
--   Y\bigl(\zeta(r)\bigr)=-\frac{3r}{2}\,i\,\zeta(r).
--   $$
--
--   Since $|3r/2|=\tfrac{3\sqrt3}{2}\le3$, the lifts $\zeta(\pm\sqrt3)$ of the critical points $q_\pm$ satisfy the hypothesis of the vertical-field criterion, and so they are fixed points of the counterexample map.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/Arnold/CriticalLifts.lean#L67-L81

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
import Definitions.hex_f3.hex_cd.Def_OAI_Geometry_Arnold_CriticalLifts

open OAI OAI.ArnoldCounterexample OAI.ArnoldCounterexample.Construction
universe uα
open scoped BigOperators ContDiff
open scoped Topology NNReal
open Set Filter
open ArnoldCounterexample.Quadric ArnoldCounterexample.Field ArnoldCounterexample.Factors
open ArnoldCounterexample.ThreePoints
open scoped ContDiff Topology Matrix
open Set Filter

theorem OAI.ArnoldCounterexample.Construction.core_otherVector (r : ℝ) (hr : r^2 = 3) :
    core (otherVector r) = (-(3*r/2)) • (Complex.I • otherVector r) := by sorry
