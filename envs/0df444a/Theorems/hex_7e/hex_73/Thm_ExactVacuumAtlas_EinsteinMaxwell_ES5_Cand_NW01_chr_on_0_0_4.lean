-- Prove2me | Theorems.hex_7e.hex_73.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_NW01_chr_on_0_0_4
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.NW01.chr_on_0_0_4
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:08:46.640902+00:00
-- url     : https://prove2.me/theorems/7e73304e-ce38-4296-ace3-10c3cf3b12ee
-- title:
--   NW01 (MP01 data with wrong W): Christoffel table entry Γ^{0}_{04}
-- statement:
--   NW01 (MP01 data with wrong W): Christoffel table entry Γ^{0}_{04}
--
--   Generated table lemma for candidate NW01 (MP01 data with wrong W): christoffel gN giN 0 0 4 equals an explicit function of (r, u) (liftRU) on dom (Set.EqOn); gN, giN are the normalised closed forms bound to candG, candGi by bind_g/bind_gi.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选的 Christoffel 表项（dom 上 EqOn）。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/NW01/Chr.lean#L394-L399; SHA-256 b8257a8bffc011512d2d8a2d47f0f0d26c002129791ae34072efca3417968f56. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_c0.hex_23.Def_Atlas_EinsteinMaxwell_ES5_Cand_NW01_Defs
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.NW01
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.NW01.chr_on_0_0_4 :
    Set.EqOn (christoffel gN giN 0 0 4) (liftRU (fun r u => (0:ℝ) : ℝ → ℝ → ℝ)) dom := by sorry
