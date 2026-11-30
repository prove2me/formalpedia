-- Prove2me | Theorems.hex_6e.hex_7d.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_NQ14_bind_F_2_2
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.NQ14.bind_F_2_2
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:06:50.212985+00:00
-- url     : https://prove2.me/theorems/6e7d5117-889d-4c2f-9675-13c721295d32
-- title:
--   NQ14 (ST03 metric with charge 2): binding of F component (2, 2)
-- statement:
--   NQ14 (ST03 metric with charge 2): binding of F component (2, 2)
--
--   For candidate NQ14 (ST03 metric with charge 2): the transcribed candidate component (candG / candGi / candF, according to F) (2, 2) equals the normalised closed form (gN / giN / FN) on dom (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选数据分量与规范化闭式在 dom 上相等。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/NQ14/EM.lean#L235-L240; SHA-256 ac1545c1393c679961b2984c4dcbf0df24c626c665be8486f27db6e956d4bc7b. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_d8.hex_4b.Def_Atlas_EinsteinMaxwell_ES5_Cand_NQ14_Defs
import Definitions.hex_19.hex_8a.Def_Atlas_EinsteinMaxwell_ES5_Cand_NQ14_EM
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.NQ14
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.NQ14.bind_F_2_2 : Set.EqOn (candF 2 2) (FN 2 2) dom := by sorry
