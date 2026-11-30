-- Prove2me | Theorems.hex_da.hex_3e.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Generic_fu_on_4_1
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.fu_on_4_1
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:03:49.401925+00:00
-- url     : https://prove2.me/theorems/da3e8b3c-9110-4db0-9ab0-31edf91fb878
-- title:
--   Generic raised field table entry F^{41}
-- statement:
--   Generic raised field table entry F^{41}
--
--   Under ESData: raise2 (giG …) (FG …) 4 1 equals the explicit expression printed in the statement on esDomain R (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 一般拟设上指标场强表项。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Generic/EM.lean#L146-L151; SHA-256 c2a580eeb69d9fe80afdff3d4b529ab4e4c848628f5a8a415390c9b8dffcdb8b. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_ef.hex_af.Def_Atlas_EinsteinMaxwell_ES5_Generic_Tables
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {R : Set ℝ} {B D A H W Φ Ψ : ℝ → ℝ}

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.fu_on_4_1 (hE : ESData R B D A H W Φ Ψ) :
    Set.EqOn (raise2 (giG B D A H W) (FG Φ Ψ) 4 1) (liftRU (fun r u => ((-1:ℝ) * B r * deriv Ψ r + (1:ℝ) * H r * W r ^ 2 * deriv Ψ r + (1:ℝ) * H r * W r * deriv Φ r) / ((1:ℝ) * B r * D r * H r) : ℝ → ℝ → ℝ)) (esDomain R) := by sorry
