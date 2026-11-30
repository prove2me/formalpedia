-- Prove2me | Theorems.hex_87.hex_71.Thm_NRR_EMP_IsEqualAreaWeight_normalizeWeight
-- name    : NRR.EMP.IsEqualAreaWeight_normalizeWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:24:24.926587+00:00
-- url     : https://prove2.me/theorems/87710ffe-0a5f-5fb6-94a5-d90995ed4a15
-- title:
--   EMP: Is Equal Area Weight normalize Weight
-- statement:
--   **Mean subtraction preserves the equal‑area property.** Subtracting the mean is a constant
--   shift, and the area vector is invariant under constant shifts (`EMP.areaVec_addConstWeight`,
--   the project). The hypothesis `hn : 0 < n` is included to match the required public signature; the proof does not depend on it, since constant‑shift invariance already gives the
--   result for every `n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean#L73-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean#L73-L82

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.IsEqualAreaWeight_normalizeWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hw : EMP.IsEqualAreaWeight K s w) (hn : 0 < n) :
    EMP.IsEqualAreaWeight K s (EMP.normalizeWeight w) := by sorry
