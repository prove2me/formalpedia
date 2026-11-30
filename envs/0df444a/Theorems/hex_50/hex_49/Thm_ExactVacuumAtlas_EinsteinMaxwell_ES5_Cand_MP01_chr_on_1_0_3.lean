-- Prove2me | Theorems.hex_50.hex_49.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_MP01_chr_on_1_0_3
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.chr_on_1_0_3
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:51:15.274376+00:00
-- url     : https://prove2.me/theorems/5049c296-f96b-4942-9228-3e10169e01d2
-- title:
--   MP01 (μ = 3, a = 1/2): Christoffel table entry Γ^{1}_{03}
-- statement:
--   MP01 (μ = 3, a = 1/2): Christoffel table entry Γ^{1}_{03}
--
--   Generated table lemma for candidate MP01 (μ = 3, a = 1/2): christoffel gN giN 1 0 3 equals an explicit function of (r, u) (liftRU) on dom (Set.EqOn); gN, giN are the normalised closed forms bound to candG, candGi by bind_g/bind_gi.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选的 Christoffel 表项（dom 上 EqOn）。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/MP01/Chr.lean#L508-L513; SHA-256 579852ad501dc5fb127d39ea1568832e6df93c261cf0e4bd33e2fe75f3430707. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_0c.hex_69.Def_Atlas_EinsteinMaxwell_ES5_Cand_MP01_Defs
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.chr_on_1_0_3 :
    Set.EqOn (christoffel gN giN 1 0 3) (liftRU (fun r u => ((-96:ℝ) * r ^ 4 * u + (240:ℝ) * r ^ 2 * u + (-6:ℝ) * u) / ((1:ℝ) * fS r ^ 3 * r) : ℝ → ℝ → ℝ)) dom := by sorry
