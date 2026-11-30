-- Prove2me | Theorems.hex_85.hex_8d.Thm_OAI_BalancedTransport_Geometry_ForwardEq_mixedD
-- name    : OAI.BalancedTransport.Geometry.ForwardEq.mixedD
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:14:28.018204+00:00
-- url     : https://prove2.me/theorems/858dd0bf-6205-413d-ab33-516e0849a2d4
-- title:
--   Fields that agree for nonnegative times have the same mixed derivatives there
-- statement:
--   A field is a function $v(t,x)$ of time $t\in\mathbb R$ and position $x\in\mathbb R^3$, with values in a normed space. It is jointly smooth when $(t,x)\mapsto v(t,x)$ is $C^\infty$. A multi-index is a list whose entries are either time or a spatial direction. The mixed derivative $\partial^av$ applies the corresponding derivatives in order, where the time derivative used on the solution side is the one-sided derivative within $[0,\infty)$; the full mixed derivative uses the ordinary time derivative instead. If $v(t,\cdot)=w(t,\cdot)$ for every $t\ge0$, then for every multi-index $a$,
--   $$
--   \partial^av(t,\cdot)=\partial^aw(t,\cdot)\qquad(t\ge0).
--   $$
--
--   So the construction may modify fields at negative times without affecting any statement about $t\ge0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/ResidualRegularity.lean#L15-L30

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity

open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open scoped Topology
open Filter Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem OAI.BalancedTransport.Geometry.ForwardEq.mixedD {v w : Field F} (h : ForwardEq v w) (a : MultiIndex) :
    ForwardEq (BalancedTransport.mixedD a v) (BalancedTransport.mixedD a w) := by sorry
