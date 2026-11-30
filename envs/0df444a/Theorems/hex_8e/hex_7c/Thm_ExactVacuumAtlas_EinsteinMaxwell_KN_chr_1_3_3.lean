-- Prove2me | Theorems.hex_8e.hex_7c.Thm_ExactVacuumAtlas_EinsteinMaxwell_KN_chr_1_3_3
-- name    : ExactVacuumAtlas.EinsteinMaxwell.KN.chr_1_3_3
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:46:03.765879+00:00
-- url     : https://prove2.me/theorems/8e7c09ef-89e2-451e-a49c-8493470b65f9
-- title:
--   KN Christoffel symbol Γ^1_{33}
-- statement:
--   KN Christoffel symbol Γ^1_{33}
--
--   Closed form of christoffel (gKN) (giKN) 1 3 3 where Σ, Δ, sin θ ≠ 0.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN Christoffel 符号闭式。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/KN/Tables.lean#L630-L643; SHA-256 82a10a4f76cd734d52eeb263411fc37d6c5cd44401612f53bdcd45891d6d7739. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.KN.chr_1_3_3 (x : Pt 4) (hS : x 1 ^ 2 + a ^ 2 * cos (x 2) ^ 2 ≠ 0) (hD : x 1 ^ 2 - 2 * M * x 1 + a ^ 2 + Q ^ 2 ≠ 0) (hs : sin (x 2) ≠ 0) :
    christoffel (gKN M a Q) (giKN M a Q) 1 3 3 x = ((-2:ℝ) * M^2 * a^4) * (x 1) * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((2:ℝ) * M^2 * a^4) * (x 1) * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-2:ℝ) * M^2 * a^2) * (x 1) ^ 3 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((1:ℝ) * M * a^6) * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * M * a^6) * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((1:ℝ) * M * a^4 * Q^2) * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * M * a^4 * Q^2) * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((3:ℝ) * M * a^4) * (x 1) ^ 2 * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((-4:ℝ) * M * a^4) * (x 1) ^ 2 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((2:ℝ) * M * a^4) * (x 1) ^ 2 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((3:ℝ) * M * a^2 * Q^2) * (x 1) ^ 2 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-3:ℝ) * M * a^2) * (x 1) ^ 4 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((4:ℝ) * M * a^2) * (x 1) ^ 4 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((2:ℝ) * M) * (x 1) ^ 6 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * a^6) * (x 1) * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((2:ℝ) * a^6) * (x 1) * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * a^6) * (x 1) * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * a^4 * Q^2) * (x 1) * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((1:ℝ) * a^4 * Q^2) * (x 1) * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * a^4 * Q^2) * (x 1) * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * a^4) * (x 1) ^ 3 * sin (x 2) ^ 6 * Ui a (x 1) (x 2) ^ 3 + ((4:ℝ) * a^4) * (x 1) ^ 3 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-3:ℝ) * a^4) * (x 1) ^ 3 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * a^2 * Q^4) * (x 1) * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((1:ℝ) * a^2 * Q^2) * (x 1) ^ 3 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-2:ℝ) * a^2 * Q^2) * (x 1) ^ 3 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((2:ℝ) * a^2) * (x 1) ^ 5 * sin (x 2) ^ 4 * Ui a (x 1) (x 2) ^ 3 + ((-3:ℝ) * a^2) * (x 1) ^ 5 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ) * Q^2) * (x 1) ^ 5 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 + ((-1:ℝ)) * (x 1) ^ 7 * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 3 := by sorry
