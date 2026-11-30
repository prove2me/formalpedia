-- Prove2me | Theorems.hex_94.hex_95.Thm_ExactVacuumAtlas_EinsteinMaxwell_KN_gi_0_0
-- name    : ExactVacuumAtlas.EinsteinMaxwell.KN.gi_0_0
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:44:31.419128+00:00
-- url     : https://prove2.me/theorems/94956912-3049-4ccb-a95b-3b12e232f1fd
-- title:
--   KN inverse component g^{00} in rational atoms
-- statement:
--   KN inverse component g^{00} in rational atoms
--
--   giKN M a Q at index (0, 0) in the atoms 1/Σ, 1/Δ.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 逆度规分量闭式。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/KN/Tables.lean#L116-L120; SHA-256 82a10a4f76cd734d52eeb263411fc37d6c5cd44401612f53bdcd45891d6d7739. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
open Real
open ExactVacuumAtlas
open scoped ContDiff
open ExactVacuumAtlas.Kerr.In (Ui Wi)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.KN
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M a Q : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.KN.gi_0_0 (x : Pt 4) : giKN M a Q 0 0 x = ((-2:ℝ) * M * a^2) * (x 1) * sin (x 2) ^ 2 * Ui a (x 1) (x 2) * Di M a Q (x 1) + ((1:ℝ) * a^4) * sin (x 2) ^ 2 * Ui a (x 1) (x 2) * Di M a Q (x 1) + ((-1:ℝ) * a^4) * Ui a (x 1) (x 2) * Di M a Q (x 1) + ((1:ℝ) * a^2 * Q^2) * sin (x 2) ^ 2 * Ui a (x 1) (x 2) * Di M a Q (x 1) + ((1:ℝ) * a^2) * (x 1) ^ 2 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) * Di M a Q (x 1) + ((-2:ℝ) * a^2) * (x 1) ^ 2 * Ui a (x 1) (x 2) * Di M a Q (x 1) + ((-1:ℝ)) * (x 1) ^ 4 * Ui a (x 1) (x 2) * Di M a Q (x 1) := by sorry
