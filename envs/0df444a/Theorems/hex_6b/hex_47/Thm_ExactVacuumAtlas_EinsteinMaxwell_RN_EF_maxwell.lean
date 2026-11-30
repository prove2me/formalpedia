-- Prove2me | Theorems.hex_6b.hex_47.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_maxwell
-- name    : ExactVacuumAtlas.EinsteinMaxwell.RN.EF.maxwell
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:49:25.567875+00:00
-- url     : https://prove2.me/theorems/6b4793e7-db0f-4774-85b2-796393d45398
-- title:
--   RN Maxwell residual vanishes
-- statement:
--   RN Maxwell residual vanishes
--
--   J^j(gRN M b, giRN M b, faradayRN Q) = 0 on domRN for every real M, b, Q.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** RN 的 J = 0（任意 b）。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/RN/EFCert.lean#L120-L124; SHA-256 357f1c6dcc9d4b1de6bc91d8180a4c7e5b75316199ee7ef426a62e658987ab64. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.RN.EF.maxwell (M b Q : ℝ) {x : Pt 4} (hx : x ∈ domRN) (j : Fin 4) :
    maxwellDiv (gRN M b) (giRN M b) (faradayRN Q) j x = 0 := by sorry
