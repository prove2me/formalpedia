-- Prove2me | Theorems.hex_81.hex_0e.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_ST03_dF_2_0_2
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.ST03.dF_2_0_2
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:15:31.626671+00:00
-- url     : https://prove2.me/theorems/810e38a9-41f3-4179-a0d1-a794b2a7fac3
-- title:
--   ST03 (μ = 2, Q = 1, β = 1/3): field-strength derivative ∂_2 F_{20}
-- statement:
--   ST03 (μ = 2, Q = 1, β = 1/3): field-strength derivative ∂_2 F_{20}
--
--   Generated table lemma for candidate ST03 (μ = 2, Q = 1, β = 1/3): pd 2 (FN 2 0) x equals the expression printed in the statement for every x ∈ dom.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选场强表项的坐标导数。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/ST03/EM.lean#L680-L683; SHA-256 e0e60237c0097c06dfd2e757f628aafa120768f0ae611b948d8b10f9d88cbebb. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.ST03.dF_2_0_2 (x : Pt 5) (hx : x ∈ dom) : pd 2 (FN 2 0) x = (0:ℝ) := by sorry
