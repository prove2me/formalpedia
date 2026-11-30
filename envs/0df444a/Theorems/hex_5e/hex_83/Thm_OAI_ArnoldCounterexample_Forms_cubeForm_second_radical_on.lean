-- Prove2me | Theorems.hex_5e.hex_83.Thm_OAI_ArnoldCounterexample_Forms_cubeForm_second_radical_on
-- name    : OAI.ArnoldCounterexample.Forms.cubeForm_second_radical_on
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:32:27.634983+00:00
-- url     : https://prove2.me/theorems/5e833484-8cd7-4cd9-81a1-4a0b4d8437e5
-- title:
--   $B^{\wedge3}$ vanishes when its second input is $B$-orthogonal to all others
-- statement:
--   Let $E$ be a real normed space and $B$ a continuous skew-symmetric bilinear form on $E$. Let $u,w\in E$ and $v_1,\dots,v_4\in E$ satisfy
--   $$
--   B(u,w)=0,\qquad B(u,v_i)=0\quad(i=1,\dots,4).
--   $$
--   Then
--   $$
--   B^{\wedge3}(w,u,v_1,\dots,v_4)=0 .
--   $$
--
--   This is the version of the radical vanishing used when the degenerate vector $u$ occupies the second slot. In the application, $u$ is the image of a bracket direction, and the first slot carries the time direction of a homotopy.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/Arnold/Volume.lean#L226-L243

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

open OAI OAI.ArnoldCounterexample OAI.ArnoldCounterexample.Forms
universe uE uF
open scoped BigOperators ContDiff
open MeasureTheory Set Filter
open scoped Matrix.Norms.Operator
open scoped Topology
open Function
open ContinuousAlternatingMap
open ContinuousAlternatingMap

theorem OAI.ArnoldCounterexample.Forms.cubeForm_second_radical_on {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hskew : ∀ u v, B u v = -B v u)
    (u w : E) (v : Fin 4 → E) (hw : B u w = 0) (hv : ∀ i, B u (v i) = 0) :
    cubeForm B (Matrix.vecCons w (Matrix.vecCons u v)) = 0 := by sorry
