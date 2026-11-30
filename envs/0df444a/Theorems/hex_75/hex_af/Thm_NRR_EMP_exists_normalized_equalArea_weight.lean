-- Prove2me | Theorems.hex_75.hex_af.Thm_NRR_EMP_exists_normalized_equalArea_weight
-- name    : NRR.EMP.exists_normalized_equalArea_weight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:24:19.043651+00:00
-- url     : https://prove2.me/theorems/75af242e-4636-5a9b-93a3-466b292b45d7
-- title:
--   EMP: exists normalized equal Area weight
-- statement:
--   **Existence of normalized equal‑area weights.** For a planar convex body `K`, `n > 0`
--   pairwise‑distinct sites `s`, there exists a weight vector that is both equal‑area and
--   normalized. Combines existence (`EMP.exists_equalArea_weights`, the project) with mean
--   subtraction (constant‑shift invariance, the project).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean#L88-L95
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeights.lean#L88-L95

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

theorem NRR.EMP.exists_normalized_equalArea_weight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Nonempty (EMP.NormalizedEqualAreaWeight K s) := by sorry
