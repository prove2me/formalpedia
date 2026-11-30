-- Prove2me | Theorems.hex_55.hex_59.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Generic_chr_on_1_2_2
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.chr_on_1_2_2
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:00:30.813992+00:00
-- url     : https://prove2.me/theorems/555968ba-8737-4a02-aebe-4ca4cf92f481
-- title:
--   Generic Christoffel table entry Γ^{1}_{22}
-- statement:
--   Generic Christoffel table entry Γ^{1}_{22}
--
--   Under ESData R B D A H W Φ Ψ: christoffel (gG …) (giG …) 1 2 2 equals an explicit expression in the radial functions and their derivatives on esDomain R (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 一般拟设的 Christoffel 表项（ESData 下）。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Generic/Chr.lean#L203-L208; SHA-256 7969b90c2a7848fc5435190d3843e621e1b6ba48aee3acc4f2df0ac792d996ba. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.chr_on_1_2_2 (hE : ESData R B D A H W Φ Ψ) :
    Set.EqOn (christoffel (gG B D A H W) (giG B D A H W) 1 2 2) (liftRU (fun r u => ((-1:ℝ) * deriv A r) / ((8:ℝ) * D r * u * (1 - u)) : ℝ → ℝ → ℝ)) (esDomain R) := by sorry
