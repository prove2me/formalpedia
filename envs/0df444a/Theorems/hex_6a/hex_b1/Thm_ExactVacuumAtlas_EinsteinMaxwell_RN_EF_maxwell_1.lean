-- Prove2me | Theorems.hex_6a.hex_b1.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_maxwell_1
-- name    : ExactVacuumAtlas.EinsteinMaxwell.RN.EF.maxwell_1
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:49:06.979641+00:00
-- url     : https://prove2.me/theorems/6ab1b146-32e7-4ce8-ac1b-c86cbee6adb5
-- title:
--   RN EF Maxwell residual J^1 = 0
-- statement:
--   RN EF Maxwell residual J^1 = 0
--
--   maxwellDiv (gRN M b) (giRN M b) (faradayRN Q) 1 = 0 on domRN for every real M, b, Q.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** RN EF Maxwell 残差分量为零（任意 b）。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/RN/EFFields.lean#L481-L485; SHA-256 bb187e59200833d971df045e4ed8f2a5d42df929974884433ed6a1a38a06f6d5. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_5a.hex_40.Def_Atlas_EinsteinMaxwell_Certificate
import Definitions.hex_ca.hex_1e.Def_Atlas_EinsteinMaxwell_RN_Defs
import Definitions.hex_7a.hex_1b.Def_Atlas_EinsteinMaxwell_RN_Frame
open Real
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.RN
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.RN
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M b Q : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.RN.EF.maxwell_1 (x : Pt 4) (hx : x ∈ domRN) :
    maxwellDiv (gRN M b) (giRN M b) (faradayRN Q) 1 x = 0 := by sorry
