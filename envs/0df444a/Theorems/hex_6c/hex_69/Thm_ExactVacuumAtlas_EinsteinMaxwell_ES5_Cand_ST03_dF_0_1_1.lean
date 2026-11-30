-- Prove2me | Theorems.hex_6c.hex_69.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_ST03_dF_0_1_1
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.ST03.dF_0_1_1
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:15:00.371584+00:00
-- url     : https://prove2.me/theorems/6c69e4cb-1b66-44ee-820e-f1a44f441492
-- title:
--   ST03 (μ = 2, Q = 1, β = 1/3): field-strength derivative ∂_1 F_{01}
-- statement:
--   ST03 (μ = 2, Q = 1, β = 1/3): field-strength derivative ∂_1 F_{01}
--
--   Generated table lemma for candidate ST03 (μ = 2, Q = 1, β = 1/3): pd 1 (FN 0 1) x equals the expression printed in the statement for every x ∈ dom.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选场强表项的坐标导数。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/ST03/EM.lean#L577-L580; SHA-256 e0e60237c0097c06dfd2e757f628aafa120768f0ae611b948d8b10f9d88cbebb. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_97.hex_9c.Def_Atlas_EinsteinMaxwell_ES5_Cand_ST03_Defs
import Definitions.hex_4a.hex_4d.Def_Atlas_EinsteinMaxwell_ES5_Cand_ST03_EM
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.ST03
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.ST03.dF_0_1_1 (x : Pt 5) (hx : x ∈ dom) : pd 1 (FN 0 1) x = ((3:ℝ)) / ((1:ℝ) * x 1 ^ 4) := by sorry
