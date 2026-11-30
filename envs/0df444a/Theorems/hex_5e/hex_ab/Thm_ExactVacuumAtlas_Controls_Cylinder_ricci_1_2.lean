-- Prove2me | Theorems.hex_5e.hex_ab.Thm_ExactVacuumAtlas_Controls_Cylinder_ricci_1_2
-- name    : ExactVacuumAtlas.Controls.Cylinder.ricci_1_2
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-15T19:21:21.032299+00:00
-- url     : https://prove2.me/theorems/5eabc81c-cda8-4435-8339-22897bef9e37
-- title:
--   ricci 1 2
-- statement:
--   Ricci component R_{12} of the cylinder control metric -dt^2 + dr^2 + dtheta^2 + sin^2theta dphi^2 (not vacuum; release-I source): for every real M (parameter unused) and (t,r,theta,phi) in domEF = {r > 0, 0 < theta < pi}, Ric(gCyl M, giCyl M)_{12} = 0. Used by Shear.ricci_transport as the reference cylinder Ricci values for the transformation law. Non-zero components: R_{22} = 1, R_{33} = sin^2 theta.
-- source:
--   He Wang, Exact Vacuum Atlas II, local source snapshot (public Git repository not yet available), commit 11fb317259353b71a41d6daed466c495cffd7db4; Atlas/Controls/CylinderTables.lean#L1522-L1527; SHA-256 6853c22124c397d8886c39820e0325b7348d66f0d0a916d41678b132205ebfee. Mathematical background: See mission/PHYSICS_BOUNDARY.md §A-F for registered definitions and literature references (Wald, Müller-Grave arXiv:0904.4184, Visser arXiv:0706.0622, Martel-Poisson gr-qc/0001069).

import Mathlib
import Definitions.hex_15.hex_f4.Def_Atlas_Controls_CylinderTables
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Definitions.hex_bf.hex_a9.Def_Atlas_Schwarzschild_Domain
open Real
open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild
open ExactVacuumAtlas
open ExactVacuumAtlas.Controls
open ExactVacuumAtlas.Controls.Cylinder
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M : ℝ)

theorem ExactVacuumAtlas.Controls.Cylinder.ricci_1_2 (x : Pt 4) (hx : x ∈ domEF)   :
    ricciOf (gCyl M) (giCyl M) 1 2 x = 0 := by sorry
